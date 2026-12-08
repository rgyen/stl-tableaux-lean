/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Support.RawClosureFreeSupport
import STLTableaux.Closure.Expansion.RawRankShape
import STLTableaux.Closure.Expansion.BranchwiseRuleShape

/-! Literal replay facts for the raw rule schemas. Clocked initial predicates
are replayed below a common syntactic target, without changing any name. -/
namespace STLTableau.Section3.ConcreteMixed
open BranchwiseExpansion
open STLTableau.Section4.Finiteness
variable {Clock Var : Type*} [DecidableEq Clock]

abbrev literalCurrent (F : TransitionForm Clock Var) : Set (Predicate Clock Var) :=
  {p | Local.predicate p ∈ F.current.locals}

abbrev literalLabels := labels (catalogue (Clock := Clock) (Var := Var)).BranchwisePExpansion
  literalCurrent

/-- A raw branch has an actual syntax witness, with its ambient reset
factored out. No alpha equivalence occurs in this statement. -/
theorem branch_raw_factor {p : Predicate Clock Var} {R : ClockResetSet Clock}
    {B : TransitionForm Clock Var} (hb : catalogue.Branch p R B) :
    ∃ J G, RawBranch p J ∧ TransitionForm.normalize? J = some G ∧ B = G.underReset R := by
  rcases hb with h | h | h
  · obtain ⟨p₀, E, J, G, rfl, hr, hm, hn, rfl⟩ := h
    exact ⟨_, G, .finite hr hm, hn, rfl⟩
  · obtain ⟨p₀, E, J, G, rfl, hr, hm, hn, rfl⟩ := h
    exact ⟨_, G, .infinite hr hm, hn, rfl⟩
  · obtain ⟨c, m, kind, a, φ, G, rfl, hn, rfl⟩ := h
    exact ⟨_, G, .opening c m kind a φ, hn, rfl⟩

/-- Every literal level extends its own initial transition. -/
theorem literal_level_extension {F G : TransitionForm Clock Var} {i : ℕ}
    (h : G ∈ literalExpansionLevel F i) : SyntacticallySubsumed F G := by
  induction i generalizing G with
  | zero => have he : G = F := h; subst G; exact .refl _
  | succ i ih =>
    obtain ⟨H, hh, p, hp, hs⟩ := h
    exact (ih hh).trans hs.extension

/-- Any witnessed expansion can stutter afterwards at the selected predicate.
In particular, replay from the initial state needs no totality assumption. -/
theorem literal_step_pad {F G : TransitionForm Clock Var} {p q : Predicate Clock Var}
    (hp : p ∈ literalCurrent F) (hs : catalogue.BranchwisePExpansion p F G)
    (hq : q ∈ literalCurrent G) (i : ℕ) : q ∈ literalLabels F (i + 1) := by
  have hc := branchwise_target_ruleClosed hs
  have hpG := hs.extension.current.locals hp
  have hm : ∀ i, G ∈ literalExpansionLevel F (i + 1) := by
    intro i
    induction i with
    | zero => exact ⟨F, rfl, p, hp, hs⟩
    | succ i ih => exact ⟨G, ih, p, hpG, Or.inl ⟨hc, rfl⟩⟩
  exact ⟨G, hm i, hq⟩

/-- A child of an initial predicate appearing at any later literal level
already occurs at level one, and at all later levels. This includes all
initial two-clock predicates, with their original clock names. -/
theorem replay_initial_child {F H G : TransitionForm Clock Var} {n : ℕ}
    {p q : Predicate Clock Var} (hH : H ∈ literalExpansionLevel F n)
    (hp : p ∈ literalCurrent F) (hs : catalogue.BranchwisePExpansion p H G)
    (hq : q ∈ literalCurrent G) (hnew : q ∉ literalCurrent H) (i : ℕ) :
    q ∈ literalLabels F (i + 1) := by
  obtain ⟨B, hb, hBG, hqB⟩ := hs.new_current_witness hq hnew
  have hFG := (literal_level_extension hH).trans hs.extension
  -- The branch rebase lemma only promises a branch below the same target;
  -- obtain the fixed raw branch explicitly to retain its current output.
  obtain ⟨J, R, raw, hn, rfl⟩ := branch_raw_factor hb
  let C := R.underReset F.current.resets
  have hC := RawClosure.raw_catalogue_branch raw hn F.current.resets
  have hCG : SyntacticallySubsumed C G := by
    refine ⟨⟨hBG.current.guards, ?_, hBG.current.locals⟩, ?_, hBG.next⟩
    · intro c a hc
      change (R.current.resets.union F.current.resets).value c = some a at hc
      cases he : R.current.resets.value c with
      | none => exact hFG.current.resets c a (by simpa only [ClockResetSet.union, he] using hc)
      | some b =>
        apply hBG.current.resets c a
        change (R.current.resets.union H.current.resets).value c = some a
        simpa only [ClockResetSet.union, he] using hc
    · apply Set.disjoint_left.2
      intro c hcG hc
      have hcR : c ∈ R.freeClocks := by
        exact Or.inr ⟨hc.1, fun hr => hc.2 (by
          change c ∈ (R.current.resets.union F.current.resets).clocks
          rw [ClockResetSet.clocks_union]; exact Or.inl hr)⟩
      have hr := RawClosure.raw_catalogue_branch raw hn ClockResetSet.empty
      rw [ConcreteContextual.underReset_empty_branchwise] at hr
      have hcp := branch_freeClocks hr hcR
      exact Set.disjoint_left.1 hFG.outerFresh hcG
        ⟨Or.inl ⟨.predicate p, hp, hcp⟩, fun hf => hc.2 (by
          change c ∈ (R.current.resets.union F.current.resets).clocks
          rw [ClockResetSet.clocks_union]; exact Or.inr hf)⟩
  have hu := TransitionForm.union_is_lub_below hFG hCG
  have hs' := ClosureCatalogue.BranchwisePExpansion.of_compatible_union hC hu.1
  exact literal_step_pad hp hs' (hu.1.right.current.locals hqB) i

/-- Upper current children are exactly literal temporal openings. -/
theorem branch_upper_literal {p : Predicate Clock Var} {Λ : ClockResetSet Clock}
    {B : TransitionForm Clock Var} (hb : catalogue.Branch p Λ B)
    {c : Clock} {m : Marker} {k : TemporalKind} {I : TimeInterval} {φ : Formula Var}
    (hq : Local.predicate (.upper c m k I φ) ∈ B.current.locals) :
    p = .plain (timedFormula k I φ) ∧
      B = (ConcreteContextual.openingForm c m k I φ).underReset Λ := by
  obtain ⟨J, R, raw, hn, rfl⟩ := branch_raw_factor hb
  obtain ⟨hp, rfl⟩ := raw.current_upper_opening c m k I φ
    ((TransitionForm.normalize_currentPredicates J hn _).1 hq)
  exact ⟨hp, congrArg (fun R => R.underReset Λ) (Option.some.inj hn).symm⟩

/-- An upper predicate absent initially carries its plain opening source in
that same literal state. This invariant uses exact predicate equality. -/
theorem literal_upper_source {F G : TransitionForm Clock Var} {i : ℕ}
    (hG : G ∈ literalExpansionLevel F i) {c : Clock} {m : Marker}
    {k : TemporalKind} {I : TimeInterval} {φ : Formula Var}
    (hq : Local.predicate (.upper c m k I φ) ∈ G.current.locals)
    (h0 : Local.predicate (.upper c m k I φ) ∉ F.current.locals) :
    Local.predicate (.plain (timedFormula k I φ)) ∈ G.current.locals := by
  induction i generalizing G with
  | zero => have he : G = F := hG; subst G; exact (h0 hq).elim
  | succ i ih =>
    obtain ⟨H, hH, p, hp, hs⟩ := hG
    by_cases hqH : Local.predicate (.upper c m k I φ) ∈ H.current.locals
    · exact hs.extension.current.locals (ih hH hqH)
    · obtain ⟨B, hb, _, hqB⟩ := hs.new_current_witness hq hqH
      have he := (branch_upper_literal hb hqB).1
      exact hs.extension.current.locals (he ▸ hp)

/-- An upper occurrence at a positive level has its opening source in its
immediate predecessor, unless that exact upper predicate was initial. -/
theorem literal_upper_source_before {F G : TransitionForm Clock Var} {i : ℕ}
    (hG : G ∈ literalExpansionLevel F (i + 1)) {c : Clock} {m : Marker}
    {k : TemporalKind} {I : TimeInterval} {φ : Formula Var}
    (hq : Local.predicate (.upper c m k I φ) ∈ G.current.locals)
    (h0 : Local.predicate (.upper c m k I φ) ∉ F.current.locals) :
    ∃ H ∈ literalExpansionLevel F i,
      Local.predicate (.plain (timedFormula k I φ)) ∈ H.current.locals := by
  obtain ⟨H, hH, p, hp, hs⟩ := hG
  refine ⟨H, hH, ?_⟩
  by_cases hqH : Local.predicate (.upper c m k I φ) ∈ H.current.locals
  · exact literal_upper_source hH hqH h0
  · obtain ⟨B, hb, _, hqB⟩ := hs.new_current_witness hq hqH
    exact (branch_upper_literal hb hqB).1 ▸ hp

/-- Literal plain-to-plain output is replayable in any context. The
clock-free branch is used unchanged; only its ambient reset is replaced. -/
theorem replay_plain_source [Infinite Clock] {θ φ : Formula Var}
    {Λ : ClockResetSet Clock} {B : TransitionForm Clock Var}
    (hb : catalogue.Branch (.plain θ) Λ B)
    (hq : Local.predicate (.plain φ) ∈ B.current.locals) (F : TransitionForm Clock Var) :
    ∃ G, catalogue.BranchwisePExpansion (.plain θ) F G ∧
      Local.predicate (.plain φ) ∈ G.current.locals := by
  obtain ⟨J, R, raw, hn, rfl⟩ := branch_raw_factor hb
  have hqJ := (TransitionForm.normalize_currentPredicates J hn _).1 hq
  have hfree := raw.plain_child_clockFree rfl hqJ
  have reset_syntax (B : MixedJ Clock Var) : resetNames B ⊆ syntaxClocks B := by
    induction B with
    | next B ih => exact ih
    | reset R B ih => exact Set.union_subset_union (Set.Subset.refl _) ih
    | conj B C ih ij => exact Set.union_subset_union ih ij
    | _ => exact Set.empty_subset _
  obtain ⟨G, hg, _⟩ := raw.safe_normalization
  have he : G = R := Option.some.inj (hg.normalizes.symm.trans hn)
  subst G
  obtain ⟨x, hx⟩ := F.allClocks_finite.exists_notMem
  have hu := RawClosure.compatible_raw_branch_of_pending
    (F := F) (p := .plain θ) (by simp [RawClosure.clocks, Judgement.freeClocks])
    raw hg x hx (by
      have hr := reset_syntax J
      rw [hfree] at hr
      exact hr.trans (Set.empty_subset _))
  exact ⟨_, .of_compatible_union (RawClosure.raw_catalogue_branch raw hn _) hu,
    hu.right.current.locals hq⟩

/-- Select an opening schema at a chosen fresh name. This constructs a raw
instance; it does not rename a transition or any of its existing predicates. -/
theorem fresh_opening_at (F : TransitionForm Clock Var) (d : Clock) (hd : d ∉ F.allClocks)
    (m : Marker) (k : TemporalKind) (I : TimeInterval) (φ : Formula Var) :
    ∃ T, catalogue.BranchwisePExpansion (.plain (timedFormula k I φ)) F T ∧
      Local.predicate (.upper d m k I φ) ∈ T.current.locals ∧
      Disjoint (RawClosure.clocks (.upper d m k I φ)) (RawClosure.nextSupport T) := by
  obtain ⟨J, R, raw, hn, he⟩ := branch_raw_factor
    (ConcreteContextual.mixed_opening_branch d m k I φ ClockResetSet.empty)
  simp only [ConcreteContextual.underReset_empty_branchwise] at he
  subst R
  have hq := (ConcreteContextual.openingForm_current_mem d m k I φ _).2 rfl
  have hJ := raw.current_upper_opening d m k I φ
    ((TransitionForm.normalize_currentPredicates J hn _).1 hq)
  have hr : resetNames J ⊆ RawClosure.clocks (.plain (timedFormula k I φ)) ∪ {d} := by
    rw [hJ.2]
    simp [resetNames, RawClosure.clocks, Judgement.freeClocks]
  obtain ⟨G, hg, _⟩ := raw.safe_normalization
  have he : G = ConcreteContextual.openingForm d m k I φ :=
    Option.some.inj (hg.normalizes.symm.trans hn)
  subst G
  have hu := RawClosure.compatible_raw_branch_of_pending
    (F := F) (by simp [RawClosure.clocks, Judgement.freeClocks]) raw hg d hd hr
  refine ⟨_, .of_compatible_union (RawClosure.raw_catalogue_branch raw hn _) hu,
    hu.right.current.locals hq, ?_⟩
  rw [RawClosure.nextSupport_union, RawClosure.nextSupport_underReset]
  simp only [RawClosure.nextSupport, ConcreteContextual.openingForm_next, Set.union_empty]
  apply Set.disjoint_left.2
  intro c hc hn
  have he : c = d := hc
  subst c
  exact hd (RawClosure.next_subset_all F hn)

/-- The infinite ambient alphabet supplies an unused opening parameter. -/
theorem fresh_opening [Infinite Clock] (F : TransitionForm Clock Var)
    (m : Marker) (k : TemporalKind) (I : TimeInterval) (φ : Formula Var) :
    ∃ d T, d ∉ F.allClocks ∧
      catalogue.BranchwisePExpansion (.plain (timedFormula k I φ)) F T ∧
      Local.predicate (.upper d m k I φ) ∈ T.current.locals ∧
      Disjoint (RawClosure.clocks (.upper d m k I φ)) (RawClosure.nextSupport T) := by
  obtain ⟨d, hd⟩ := F.allClocks_finite.exists_notMem
  obtain ⟨T, ht, hp, hpend⟩ := fresh_opening_at F d hd m k I φ
  exact ⟨d, T, hd, ht, hp, hpend⟩

/-- From a plain temporal source, its body is available two steps later.
Both clocks of the chosen upper check are freshly instantiated, while the
whole pre-existing transition and all its clock names remain fixed. -/
theorem fresh_temporal_body [Infinite Clock] (F : TransitionForm Clock Var)
    (m : Marker) (k : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (hp : Local.predicate (.plain (timedFormula k I φ)) ∈ F.current.locals) :
    ∃ U, U ∈ literalExpansionLevel F 2 ∧
      Local.predicate (.plain φ) ∈ U.current.locals := by
  classical
  obtain ⟨d, T, hd, ht, hpT, hpend⟩ := fresh_opening F m k I φ
  obtain ⟨e, he⟩ := T.allClocks_finite.exists_notMem
  have hdT : d ∈ T.allClocks := by
    exact RawClosure.current_subset_all T
      (Or.inl (Or.inr (RawClosure.local_predicate_support hpT (by
        simp [RawClosure.clocks, Judgement.freeClocks]))))
  have hde : d ≠ e := fun h => he (h ▸ hdT)
  obtain ⟨B, raw, hq, hr⟩ := upper_plain_instance d e m k I φ hde
  obtain ⟨G, hg, _⟩ := raw.safe_normalization
  have hu := RawClosure.compatible_raw_branch_of_pending hpend raw hg e he
    (by simpa [RawClosure.clocks, Judgement.freeClocks, Set.pair_comm] using hr)
  have hs := ClosureCatalogue.BranchwisePExpansion.of_compatible_union
    (RawClosure.raw_catalogue_branch raw hg.normalizes T.current.resets) hu
  exact ⟨_, ⟨T, ⟨F, rfl, _, hp, ht⟩, _, hpT, hs⟩,
    hu.right.current.locals ((TransitionForm.normalize_currentPredicates B hg.normalizes _).2 hq)⟩

end STLTableau.Section3.ConcreteMixed
