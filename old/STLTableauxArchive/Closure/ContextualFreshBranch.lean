/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Closure.Catalogue.FaithfulContextualFreshBranch
import STLTableauxArchive.Closure.AlphaInvariantTransport
import STLTableauxArchive.Closure.AlphaRepresentatives

namespace STLTableau.Section3.TransitionForm
variable {Clock Var : Type*}

/-- Choose fresh representatives before adding the inherited outer reset.
The source current part is unchanged, and the inherited assignments are
retained literally rather than alpha-renamed. -/
theorem contextual_compatible_branch [Infinite Clock] (Φ F : TransitionForm Clock Var) :
    ∃ (e : Equiv.Perm Clock) (Fa : TransitionForm Clock Var),
      (∀ N, Φ.nextPart = some N → ∀ c ∈ N.localClocks \ N.resets.clocks, e c = c) ∧
      AlphaEquivalent Fa F ∧
      (Φ.alphaNext e).UnionCompatible (Fa.underReset Φ.current.resets) := by
  obtain ⟨e,hfix,hnextFresh⟩ := Φ.exists_fresh_next F.freeClocks F.freeClocks_finite
  let Φa := Φ.alphaNext e
  obtain ⟨Fa,hFa,hrawFresh⟩ := F.exists_fresh_alpha Φa.allClocks Φa.allClocks_finite
  have hsourceNext : ∀ N, Φa.nextPart = some N → Disjoint N.resets.clocks Fa.allClocks := by
    intro N hn
    apply Set.disjoint_left.2
    intro c hc hf
    rcases hf with hf | hf
    · exact Set.disjoint_left.1 (hnextFresh N hn) hc (by rwa [hFa.freeClocks] at hf)
    · exact Set.disjoint_left.1 hrawFresh hf (Or.inr (nextResets_subset_bound hn hc))
  have hrawCurrent : Disjoint Fa.current.resets.clocks Φ.current.resets.clocks :=
    hrawFresh.mono (fun _ h => Or.inl h) (fun _ h => Or.inr (Or.inl h))
  have hrawCon : Fa.current.resets.Consistent Φ.current.resets :=
    ClockResetSet.consistent_of_disjoint hrawCurrent
  have hcur : Φa.current.resets.Consistent (Fa.underReset Φ.current.resets).current.resets := by
    intro c a b ha hb
    have hi := ClockResetSet.subset_union_right Fa.current.resets Φ.current.resets hrawCon c a ha
    exact Option.some.inj (hi.symm.trans hb)
  refine ⟨e,Fa,hfix,hFa,unionCompatible_of_captureFree _ _ hcur ?_ ?_ ?_ ?_ ?_⟩
  · change Disjoint (Fa.current.resets.union Φ.current.resets).clocks _
    rw [ClockResetSet.clocks_union]
    apply Disjoint.union_left
    · apply Set.disjoint_left.2
      intro c hc hf
      exact Set.disjoint_left.1 hrawFresh (Or.inl hc) (Or.inl (Or.inr hf))
    · exact Set.disjoint_left.2 (fun _ hc hf => hf.2 hc)
  · apply Set.disjoint_left.2
    intro c hc hf
    exact hf.2 ((ClockResetSet.clocks_union _ _).symm ▸ Or.inr hc)
  · intro N M hn hm
    apply Set.disjoint_left.2
    intro c hc hf
    have hm' : Fa.nextPart = some M := hm
    exact Set.disjoint_left.1 hrawFresh (nextResets_subset_bound hm' hc)
      (nextLocalClocks_subset_all hn hf.1)
  · intro N M hn hm
    apply Set.disjoint_left.2
    intro c hc hf
    have hm' : Fa.nextPart = some M := hm
    exact Set.disjoint_left.1 (hsourceNext N hn) hc
      (nextLocalClocks_subset_all hm' hf.1)
  · intro N M hn hm
    apply ClockResetSet.consistent_of_disjoint
    exact (hsourceNext N hn).mono_right
      (fun _ hc => Or.inr (nextResets_subset_bound (show Fa.nextPart = some M from hm) hc))

/-- Full semantic and invariant gluing for a raw branch under its actual
inherited reset. No compatibility assumption is left to the caller. -/
theorem contextual_satisfied_union [Infinite Clock] (Φ F : TransitionForm Clock Var)
    (hg : F.current.guards = ∅) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (hΦ : Φ.holds σ P α k) (hF : F.holds σ P (Φ.current.resets.apply α) k)
    (hiΦ : Φ.EvaluatedInvariant σ P α k)
    (hiF : F.EvaluatedInvariant σ P (Φ.current.resets.apply α) k) :
    ∃ (e : Equiv.Perm Clock) (Fa : TransitionForm Clock Var),
      (∀ N, Φ.nextPart = some N → ∀ c ∈ N.localClocks \ N.resets.clocks, e c = c) ∧
      AlphaEquivalent Fa F ∧
      (Φ.alphaNext e).UnionCompatible (Fa.underReset Φ.current.resets) ∧
      ((Φ.alphaNext e).union (Fa.underReset Φ.current.resets)).holds σ P α k ∧
      ((Φ.alphaNext e).union (Fa.underReset Φ.current.resets)).EvaluatedInvariant σ P α k := by
  obtain ⟨e,Fa,hfix,hFa,hcon⟩ := contextual_compatible_branch Φ F
  have hΦa : AlphaEquivalent (Φ.alphaNext e) Φ := .next Φ e hfix
  have hFaG : Fa.current.guards = ∅ := hFa.current_guards.trans hg
  have hBa := (Fa.underReset_holds Φ.current.resets hFaG σ P α k).2
    ((hFa.holds σ P (Φ.current.resets.apply α) k).2 hF)
  have hiBa := (Fa.underReset_evaluatedInvariant Φ.current.resets σ P α k).2
    ((hFa.evaluatedInvariant σ P (Φ.current.resets.apply α) k).2 hiF)
  exact ⟨e,Fa,hfix,hFa,hcon,
    (hcon.holds σ P α k).2 ⟨(hΦa.holds σ P α k).2 hΦ,hBa⟩,
    hcon.evaluatedInvariant σ P α k ((hΦa.evaluatedInvariant σ P α k).2 hiΦ) hiBa⟩

end STLTableau.Section3.TransitionForm
