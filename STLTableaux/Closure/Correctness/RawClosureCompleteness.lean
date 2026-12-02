/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Subsumption.InvariantTransport
import STLTableaux.Closure.Correctness.RawClosureStep

namespace STLTableau.Section3.RawClosure
open STLTableau.Section4.Finiteness
variable {Clock Var : Type*} [DecidableEq Clock]

private theorem branch_source_nonatomic {p : Predicate Clock Var} {R : ClockResetSet Clock}
    {G : TransitionForm Clock Var} (hb : ConcreteMixed.catalogue.Branch p R G) :
    ¬ p.IsAtomic := by
  rcases hb with h | h | h
  · obtain ⟨p₀, E, J, H, rfl, hr, hm, _, _⟩ := h
    exact (RawBranch.finite hr hm).source_nonatomic
  · obtain ⟨p₀, E, J, H, rfl, hr, hm, _, _⟩ := h
    exact (RawBranch.infinite hr hm).source_nonatomic
  · obtain ⟨c, m, kind, a, φ, H, rfl, _, _⟩ := h
    exact (RawBranch.opening c m kind a φ).source_nonatomic

/-- Select the fresh rule parameter BEFORE selecting a satisfied preserving
branch. The chosen branch is an actual rule instance, and the source is kept
literally; no existing current or next clock is renamed. -/
theorem exists_preserving_fresh_step [Infinite Clock]
    (F : TransitionForm Clock Var) (good : Good F)
    (p : Predicate Clock Var) (hp : Local.predicate p ∈ F.current.locals)
    (ho : ¬ ConcreteMixed.catalogue.RuleClosedFor F p)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hs : F.holds σ P α k) (hi : F.EvaluatedInvariant σ P α k)
    (hst : F.UnderlyingStable σ P) :
    ∃ U, FreshStep p F U ∧ Good U ∧ U.holds σ P α k ∧
      U.EvaluatedInvariant σ P α k ∧ U.UnderlyingStable σ P ∧
      FaithfulClosure.rank ConcreteMixed.catalogue U <
        FaithfulClosure.rank ConcreteMixed.catalogue F := by
  classical
  have hex : ∃ B, ConcreteMixed.catalogue.Branch p F.current.resets B := by
    by_contra hn
    exact ho (Or.inl hn)
  obtain ⟨C, hc⟩ := hex
  have hna := branch_source_nonatomic hc
  obtain ⟨x, B, G, hx, raw, hfresh, hreset, hhistory, hsafe, hguards, htrue, hfull, hstable⟩ :=
    exists_selected_branch_history p (good.ready.1 _ hp) hna (.predicate p)
      F.allClocks F.allClocks_finite σ P (F.current.resets.apply α) k
      (hi.1 (.predicate p) hp)
      (hst p.formula (Or.inl ⟨p, hp, rfl⟩)) (hs.1.2 (.predicate p) hp)
  have hxF : x ∉ F.allClocks := fun h => hx (Or.inl (Or.inl h))
  have hb : resetNames B ⊆ clocks p ∪ {x} := by
    simpa only [syntax_predicate_clocks] using hreset
  have hu := compatible_raw_branch good hp ho raw hsafe x hxF hb
  let H := G.underReset F.current.resets
  let U := F.union H
  have hstep : FreshStep p F U :=
    ⟨x, B, G, hxF, raw, hsafe.normalizes, hb, hu, rfl⟩
  have hsH : H.holds σ P α k :=
    (TransitionForm.underReset_holds G F.current.resets hguards σ P α k).2 htrue
  have hiH : H.EvaluatedInvariant σ P α k :=
    (G.underReset_evaluatedInvariant F.current.resets σ P α k).2 hfull
  have hstH : H.UnderlyingStable σ P := hstable
  refine ⟨U, hstep, fresh_step_good good hp ho raw hsafe x hxF hb,
    (hu.holds σ P α k).2 ⟨hs, hsH⟩,
    hu.evaluatedInvariant σ P α k hi hiH, ?_, ?_⟩
  · intro φ hφ
    rw [TransitionForm.underlyingFormulas_union] at hφ
    exact hφ.elim (hst φ) (hstH φ)
  · exact ConcreteMixed.branchwise_open_potential_decrease hp ho hstep.expansion

/-- A finite actual construction. Every edge records a globally fresh rule
instance and satisfaction, full evaluated invariants and stability at its
successor. Clock separation along the path follows by induction. -/
inductive PreservingPath (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) :
    TransitionForm Clock Var → TransitionForm Clock Var → Prop where
  | nil (F) : PreservingPath σ P α k F F
  | cons {p F G H} : Local.predicate p ∈ F.current.locals →
      (¬ ConcreteMixed.catalogue.RuleClosedFor F p) → FreshStep p F G →
      G.holds σ P α k → G.EvaluatedInvariant σ P α k → G.UnderlyingStable σ P →
      PreservingPath σ P α k G H → PreservingPath σ P α k F H

theorem FreshStep.good {F G : TransitionForm Clock Var} {p : Predicate Clock Var}
    (h : FreshStep p F G) (good : Good F) (hp : Local.predicate p ∈ F.current.locals)
    (ho : ¬ ConcreteMixed.catalogue.RuleClosedFor F p) : Good G := by
  obtain ⟨x, B, R, hx, raw, hn, hb, _, rfl⟩ := h
  obtain ⟨T, ht, _⟩ := raw.safe_normalization
  have he : T = R := Option.some.inj (ht.normalizes.symm.trans hn)
  subst T
  exact fresh_step_good good hp ho raw ht x hx hb

/-- Induction on the actual finite construction: the structural invariant
is preserved together with the semantic data recorded at each edge. -/
theorem PreservingPath.good {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    {F H : TransitionForm Clock Var} (path : PreservingPath σ P α k F H)
    (good : Good F) : Good H := by
  induction path with
  | nil => exact good
  | cons hp ho hs _ _ _ _ ih => exact ih (hs.good good hp ho)

theorem PreservingPath.extension {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    {F H : TransitionForm Clock Var} (path : PreservingPath σ P α k F H) :
    SyntacticallySubsumed F H := by
  induction path with
  | nil => exact .refl _
  | cons _ _ hs _ _ _ _ ih => exact hs.extension.trans ih

/-- Closure termination is strong induction on the open-predicate potential,
not a quotient or a first-appearance replay argument. -/
theorem satisfied_closed_extension [Infinite Clock]
    (F : TransitionForm Clock Var) (good : Good F)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hs : F.holds σ P α k) (hi : F.EvaluatedInvariant σ P α k)
    (hst : F.UnderlyingStable σ P) :
    ∃ H, PreservingPath σ P α k F H ∧ ConcreteMixed.catalogue.IsClosed H ∧
      Good H ∧ H.holds σ P α k ∧ H.EvaluatedInvariant σ P α k ∧ H.UnderlyingStable σ P := by
  classical
  have main : ∀ n (G : TransitionForm Clock Var),
      FaithfulClosure.rank ConcreteMixed.catalogue G = n → Good G →
      G.holds σ P α k → G.EvaluatedInvariant σ P α k → G.UnderlyingStable σ P →
      ∃ H, PreservingPath σ P α k G H ∧ ConcreteMixed.catalogue.IsClosed H ∧
        Good H ∧ H.holds σ P α k ∧ H.EvaluatedInvariant σ P α k ∧ H.UnderlyingStable σ P := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro G hn hgood hsat hinv hstable
      by_cases hc : ConcreteMixed.catalogue.IsClosed G
      · exact ⟨G, .nil G, hc, hgood, hsat, hinv, hstable⟩
      · have hopen := hc
        unfold ClosureCatalogue.IsClosed at hopen
        push Not at hopen
        obtain ⟨p, hp, ho⟩ := hopen
        obtain ⟨U, hstep, hUgood, hUs, hUi, hUst, hdec⟩ :=
          exists_preserving_fresh_step G hgood p hp ho σ P α k hsat hinv hstable
        obtain ⟨H, hpath, hclosed, hH⟩ := ih _ (by omega) U rfl hUgood hUs hUi hUst
        exact ⟨H, .cons hp ho hstep hUs hUi hUst hpath, hclosed, hH⟩
  exact main _ F rfl good hs hi hst

/-- The syntactic record of fresh introductions, with the semantic data erased. -/
inductive FreshConstruction : TransitionForm Clock Var → TransitionForm Clock Var → Prop where
  | nil (F) : FreshConstruction F F
  | cons {p F G H} : Local.predicate p ∈ F.current.locals →
      (¬ ConcreteMixed.catalogue.RuleClosedFor F p) → FreshStep p F G →
      FreshConstruction G H → FreshConstruction F H

theorem PreservingPath.freshConstruction {σ : FiniteSignal Var}
    {P : IntervalPartition σ.domain} {α : ClockValuation Clock}
    {k : STLTableau.Judgement.Position P} {F H : TransitionForm Clock Var}
    (path : PreservingPath σ P α k F H) : FreshConstruction F H := by
  induction path with
  | nil F => exact .nil F
  | cons hp ho hs _ _ _ _ ih => exact .cons hp ho hs ih

theorem FreshConstruction.good {F H : TransitionForm Clock Var}
    (path : FreshConstruction F H) (good : Good F) : Good H := by
  induction path with
  | nil => exact good
  | cons hp ho hs _ ih => exact ih (hs.good good hp ho)

theorem FreshConstruction.allClocks_mono {F H : TransitionForm Clock Var}
    (path : FreshConstruction F H) : F.allClocks ⊆ H.allClocks := by
  induction path with
  | nil => exact Set.Subset.refl _
  | cons _ _ hs _ ih => exact hs.allClocks_mono.trans ih

/-- Raw catalogue completeness on the construction invariant. A minimal
closure is chosen below the literal satisfied closed extension. Restriction
preserves clock separation and readiness; its pending clause is vacuous
because every retained current predicate is now rule-closed. -/
theorem satisfied_closure_exists [Infinite Clock]
    (F : TransitionForm Clock Var) (good : Good F)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hs : F.holds σ P α k) (hi : F.EvaluatedInvariant σ P α k)
    (hst : F.UnderlyingStable σ P) :
    ∃ U H, ConcreteMixed.catalogue.IsClosure F U ∧ Good U ∧
      U.holds σ P α k ∧ U.EvaluatedInvariant σ P α k ∧ U.UnderlyingStable σ P ∧
      PreservingPath σ P α k F H ∧ ConcreteMixed.catalogue.IsClosed H ∧
      SyntacticallySubsumed U H := by
  obtain ⟨H, hpath, hcH, hgood, hsH, hiH, hstH⟩ :=
    satisfied_closed_extension F good σ P α k hs hi hst
  obtain ⟨U, hcU, hUH⟩ := ConcreteMixed.catalogue.exists_minimal_closed_extension_below
    hpath.extension hcH
  have hUgood : Good U :=
    ⟨ready_mono hUH hgood.ready, separated_mono hUH.current.locals hgood.current,
      nextSeparated_mono hUH hgood.next,
      fun p hp ho => False.elim (ho (hcU.closed p hp))⟩
  exact ⟨U, H, hcU, hUgood, hUH.sound σ P α k hsH,
    hUH.evaluatedInvariant σ P α k hiH, hUH.underlyingStable σ P hstH, hpath, hcH, hUH⟩

end STLTableau.Section3.RawClosure
