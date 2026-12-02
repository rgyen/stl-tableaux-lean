/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Correctness.RawClockSeparation

namespace STLTableau.Section3.RawClosure
open STLTableau.Section4.Finiteness
variable {Clock Var : Type*} [DecidableEq Clock]

/-- A literal expansion with one selected globally fresh rule parameter.
Every source component and every existing clock name is retained. -/
def FreshStep (p : Predicate Clock Var) (F U : TransitionForm Clock Var) : Prop :=
  ∃ (x : Clock) (B : MixedJ Clock Var) (G : TransitionForm Clock Var),
    x ∉ F.allClocks ∧ RawBranch p B ∧ TransitionForm.normalize? B = some G ∧
    resetNames B ⊆ clocks p ∪ {x} ∧
    F.UnionCompatible (G.underReset F.current.resets) ∧
    U = F.union (G.underReset F.current.resets)

theorem FreshStep.expansion {p : Predicate Clock Var} {F U : TransitionForm Clock Var}
    (h : FreshStep p F U) : ConcreteMixed.catalogue.BranchwisePExpansion p F U := by
  obtain ⟨x, B, G, hx, raw, hn, hb, hu, rfl⟩ := h
  exact .of_compatible_union (raw_catalogue_branch raw hn _) hu

theorem FreshStep.extension {p : Predicate Clock Var} {F U : TransitionForm Clock Var}
    (h : FreshStep p F U) : SyntacticallySubsumed F U := h.expansion.extension

/-- Literal union never removes a previously allocated name. Consequently
freshness at a step also excludes every earlier name in that construction. -/
theorem FreshStep.allClocks_mono {p : Predicate Clock Var} {F U : TransitionForm Clock Var}
    (h : FreshStep p F U) : F.allClocks ⊆ U.allClocks := by
  obtain ⟨x, B, G, hx, raw, hn, hb, hu, rfl⟩ := h
  rw [NormalizationSupport.allClocks_union]
  exact Set.subset_union_left

/-- The local compatibility proof: old source clocks may be next-reset only
when the open predicate's clocks are absent from the already assembled next
part. The only other reset clock is globally fresh. -/
theorem compatible_raw_branch_of_pending {F : TransitionForm Clock Var}
    {p : Predicate Clock Var} (pending : Disjoint (clocks p) (nextSupport F))
    {B : MixedJ Clock Var} (raw : RawBranch p B)
    {G : TransitionForm Clock Var} (hg : SafeNormalization B G)
    (x : Clock) (hx : x ∉ F.allClocks)
    (hb : resetNames B ⊆ clocks p ∪ {x}) :
    F.UnionCompatible (G.underReset F.current.resets) := by
  have hG : G.allClocks ⊆ clocks p ∪ {x} := hg.allClocks_subset_syntax.trans
    (by simpa only [syntax_predicate_clocks] using (raw.syntaxClocks_subset_source_union_singleton x
      (by simpa only [syntax_predicate_clocks] using hb)))
  have hrG := raw_current_resets raw hg x hb
  have hR : F.current.resets.clocks ⊆ F.allClocks :=
    Set.subset_union_right.trans (current_subset_all F)
  have hnG : nextSupport G ⊆ clocks p ∪ {x} := (next_subset_all G).trans hG
  have hnFG : Disjoint (nextSupport F) (nextSupport G) := by
    apply Set.disjoint_left.2
    intro c hcF hcG
    rcases hnG hcG with hcp | hcx
    · exact Set.disjoint_left.1 pending hcp hcF
    · have he : c = x := hcx
      subst c
      exact hx (next_subset_all F hcF)
  apply TransitionForm.unionCompatible_of_captureFree
  · intro c a b hca hcb
    change (G.current.resets.union F.current.resets).value c = some b at hcb
    cases he : G.current.resets.value c with
    | none =>
      have hf : F.current.resets.value c = some b := by
        simpa only [ClockResetSet.union, he] using hcb
      exact Option.some.inj (hca.symm.trans hf)
    | some v =>
      have hcx : c = x := hrG ⟨v, he⟩
      subst c
      exact False.elim (hx (hR ⟨a, hca⟩))
  · apply Set.disjoint_left.2
    intro c hc hf
    change c ∈ (G.current.resets.union F.current.resets).clocks at hc
    rw [ClockResetSet.clocks_union] at hc
    rcases hc with hc | hc
    · have he : c = x := hrG hc
      subst c
      exact hx (Or.inl (Or.inr hf))
    · exact hf.2 hc
  · apply Set.disjoint_left.2
    intro c hc hf
    exact hf.2 (by
      change c ∈ (G.current.resets.union F.current.resets).clocks
      rw [ClockResetSet.clocks_union]
      exact Or.inr hc)
  · intro N M hN hM
    change G.nextPart = some M at hM
    exact hnFG.symm.mono
      (by rw [nextSupport, hM]; exact Set.subset_union_right)
      (by
        rw [nextSupport, hN]
        exact Set.sdiff_subset.trans (Set.subset_union_right.trans Set.subset_union_left))
  · intro N M hN hM
    change G.nextPart = some M at hM
    exact hnFG.mono
      (by rw [nextSupport, hN]; exact Set.subset_union_right)
      (by
        rw [nextSupport, hM]
        exact Set.sdiff_subset.trans (Set.subset_union_right.trans Set.subset_union_left))
  · intro N M hN hM
    change G.nextPart = some M at hM
    apply ClockResetSet.consistent_of_disjoint
    exact hnFG.mono
      (by rw [nextSupport, hN]; exact Set.subset_union_right)
      (by rw [nextSupport, hM]; exact Set.subset_union_right)

/-- The structural invariant supplies the pending-clock premise for each
current predicate that has not yet been closed. -/
theorem compatible_raw_branch {F : TransitionForm Clock Var} (good : Good F)
    {p : Predicate Clock Var} (hp : Local.predicate p ∈ F.current.locals)
    (ho : ¬ ConcreteMixed.catalogue.RuleClosedFor F p)
    {B : MixedJ Clock Var} (raw : RawBranch p B)
    {G : TransitionForm Clock Var} (hg : SafeNormalization B G)
    (x : Clock) (hx : x ∉ F.allClocks)
    (hb : resetNames B ⊆ clocks p ∪ {x}) :
    F.UnionCompatible (G.underReset F.current.resets) :=
  compatible_raw_branch_of_pending (good.pending p hp ho) raw hg x hx hb

/-- Preservation of the full structural invariant by an open literal step. -/
theorem fresh_step_good {F : TransitionForm Clock Var} (good : Good F)
    {p : Predicate Clock Var} (hp : Local.predicate p ∈ F.current.locals)
    (ho : ¬ ConcreteMixed.catalogue.RuleClosedFor F p)
    {B : MixedJ Clock Var} (raw : RawBranch p B)
    {G : TransitionForm Clock Var} (hg : SafeNormalization B G)
    (x : Clock) (hx : x ∉ F.allClocks)
    (hb : resetNames B ⊆ clocks p ∪ {x}) :
    Good (F.union (G.underReset F.current.resets)) := by
  let H := G.underReset F.current.resets
  have hu := compatible_raw_branch good hp ho raw hg x hx hb
  have he : ConcreteMixed.catalogue.BranchwisePExpansion p F (F.union H) :=
    .of_compatible_union (raw_catalogue_branch raw hg.normalizes _) hu
  have hpc := ConcreteMixed.branchwise_target_ruleClosed he
  have hG : G.allClocks ⊆ clocks p ∪ {x} := hg.allClocks_subset_syntax.trans
    (by simpa only [syntax_predicate_clocks] using (raw.syntaxClocks_subset_source_union_singleton x
      (by simpa only [syntax_predicate_clocks] using hb)))
  have hCG : G.current.localClocks ⊆ {x} := by
    rintro c ⟨l, hl, hc⟩
    cases l with
    | terminal => cases hc
    | marker m => cases hc
    | predicate q =>
      have hq := (TransitionForm.normalize_currentPredicates B hg.normalizes q).1 hl
      have hsub := raw.current_child_subset_singleton x
        (by simpa only [syntax_predicate_clocks] using hb) q hq
      rw [syntax_predicate_clocks] at hsub
      exact hsub hc
  have hCF : F.current.localClocks ⊆ F.allClocks :=
    (Set.subset_union_right.trans Set.subset_union_left).trans (current_subset_all F)
  have hcross : Disjoint F.current.localClocks G.current.localClocks := by
    apply Set.disjoint_left.2
    intro c hcF hcG
    have he : c = x := hCG hcG
    subst c
    exact hx (hCF hcF)
  have layout := raw_layout raw hg.normalizes
  have hnFG : Disjoint (nextSupport F) (nextSupport G) := by
    apply Set.disjoint_left.2
    intro c hcF hcG
    rcases hG (next_subset_all G hcG) with hcp | hcx
    · exact Set.disjoint_left.1 (good.pending p hp ho) hcp hcF
    · have he : c = x := hcx
      subst c
      exact hx (next_subset_all F hcF)
  refine ⟨?_, separated_union good.current layout.1 hcross, ?_, ?_⟩
  · apply (TransitionForm.ready_union F H).2
    exact ⟨good.ready, (TransitionForm.ready_underReset G _).2
      (TransitionForm.normalize_ready B hg.normalizes (raw.ready (good.ready.1 _ hp)))⟩
  · intro N hN
    cases hf : F.nextPart with
    | none =>
      cases hgn : G.nextPart with
      | none => simp [TransitionForm.union, TransitionForm.unionNext,
          TransitionForm.underReset, hf, hgn] at hN
      | some M =>
        have hNM : M = N := Option.some.inj (by
          simpa only [TransitionForm.union, TransitionForm.unionNext, H,
            TransitionForm.underReset, hf, hgn] using hN)
        subst N
        exact layout.2.1 M hgn
    | some M =>
      cases hgn : G.nextPart with
      | none =>
        have hMN : M = N := Option.some.inj (by
          simpa only [TransitionForm.union, TransitionForm.unionNext, H,
            TransitionForm.underReset, hf, hgn] using hN)
        subst N
        exact good.next M hf
      | some K =>
        have hMN : M.union K = N := Option.some.inj (by
          simpa only [TransitionForm.union, TransitionForm.unionNext, H,
            TransitionForm.underReset, hf, hgn] using hN)
        subst N
        apply separated_union (good.next M hf) (layout.2.1 K hgn)
        exact hnFG.mono
          (by rw [nextSupport, hf]; exact Set.subset_union_right.trans Set.subset_union_left)
          (by rw [nextSupport, hgn]; exact Set.subset_union_right.trans Set.subset_union_left)
  · intro q hq hqo
    change Local.predicate q ∈ F.current.locals ∪ G.current.locals at hq
    change Disjoint (clocks q) (nextSupport (F.union H))
    rw [nextSupport_union, nextSupport_underReset]
    rcases hq with hqF | hqG
    · apply Disjoint.union_right
      · exact good.pending q hqF
          (fun hc => hqo (FaithfulClosure.mixed_ruleClosed_mono hu.left q hc))
      · apply Set.disjoint_left.2
        intro c hcq hcG
        rcases hG (next_subset_all G hcG) with hcp | hcx
        · have hne : q ≠ p := fun heq => by subst q; exact hqo hpc
          exact Set.disjoint_left.1 (good.current q p hqF hp hne) hcq hcp
        · have heq : c = x := hcx
          subst c
          exact hx (hCF (local_predicate_support hqF hcq))
    · apply Disjoint.union_right
      · apply Set.disjoint_left.2
        intro c hcq hcn
        have heq : c = x := hCG (local_predicate_support hqG hcq)
        subst c
        exact hx (next_subset_all F hcn)
      · exact layout.2.2.mono_left (local_predicate_support hqG)

end STLTableau.Section3.RawClosure
