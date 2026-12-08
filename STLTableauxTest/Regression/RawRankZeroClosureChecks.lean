/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Correctness.RawRankZeroClosure

namespace STLTableau.Section3
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]

/-- The zero-rank conclusion concerns membership in the previous syntactic
pool, not atomicity of all retained current predicates. -/
example {F : TransitionForm Clock Var} {i : ℕ}
    (hz : ConcreteMixed.literalLevelRank F (i + 1) = 0)
    (c : Clock) (m : Marker) (t : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (hp : Predicate.upper c m t I φ ∈ ConcreteMixed.literalLabels F (i + 1)) :
    Predicate.upper c m t I φ ∈ ConcreteMixed.literalLabels F i := by
  exact ConcreteMixed.literal_positive_mem_previous_of_rank_zero hz hp
    (by simp [Predicate.complexity])

/-- Retained non-atomic predicates occur at zero-rank levels: any literal
step at one can be padded while rank reaches zero. No atomic-only claim can
be inferred even when the selected predicate is already rule-closed. -/
example {F G : TransitionForm Clock Var} {p : Predicate Clock Var}
    (hp : p ∈ ConcreteMixed.literalCurrent F) (hna : ¬ p.IsAtomic)
    (step : ConcreteMixed.catalogue.BranchwisePExpansion p F G) :
    ∃ k, ConcreteMixed.literalLevelRank F k = 0 ∧
      p ∈ ConcreteMixed.literalLabels F k ∧ ¬ p.IsAtomic := by
  obtain ⟨k, hk⟩ := ConcreteMixed.literal_rank_eventually_zero F
  exact ⟨k + 1, hk _ (Nat.le_add_right k _),
    ConcreteMixed.literal_step_pad hp step (step.extension.current.locals hp) k, hna⟩

/-- All minimal closures share a literal expansion level at or beyond the
first zero. This common-level theorem assumes no semantic premises. -/
example (F : TransitionForm Clock Var) :
    ∃ k N, ConcreteMixed.literalLevelRank F k = 0 ∧ k ≤ N ∧
      ∀ U, ConcreteMixed.catalogue.IsClosure F U →
        U ∈ ConcreteMixed.literalExpansionLevel F N := by
  obtain ⟨k, hz, hfirst⟩ := ConcreteMixed.literal_first_rank_zero F
  obtain ⟨N, hkN, hN⟩ :=
    ConcreteMixed.all_closures_mem_literal_level_at_first_rank_zero F k hz hfirst
  exact ⟨k, N, hz, hkN, hN⟩

/-- Empty inputs have first zero at zero and need no padding predicate. -/
example : ∃ N ≥ 0, ∀ U,
    ConcreteMixed.catalogue.IsClosure
      (TransitionForm.ofState (StateForm.empty : StateForm Nat Unit)) U →
    U ∈ ConcreteMixed.literalExpansionLevel
      (TransitionForm.ofState (StateForm.empty : StateForm Nat Unit)) N := by
  apply ConcreteMixed.all_closures_mem_literal_level_at_first_rank_zero _ 0
  · simp [ConcreteMixed.literalLevelRank, BranchwiseExpansion.rank,
      BranchwiseExpansion.fresh_zero, ConcreteMixed.literalCurrent,
      TransitionForm.ofState, StateForm.empty]
  · intro i hi
    omega

/-- From any good satisfied member of a zero-rank level, finite fresh search
terminates while the final predicates stay in that same pool. -/
example (F G : TransitionForm Clock Var) (k : ℕ)
    (hz : ConcreteMixed.literalLevelRank F k = 0)
    (hG : G ∈ ConcreteMixed.literalExpansionLevel F k) (good : RawClosure.Good G)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (j : STLTableau.Judgement.Position P)
    (hs : G.holds σ P α j) (hi : G.EvaluatedInvariant σ P α j)
    (hst : G.UnderlyingStable σ P) :
    ∃ H n, RawClosure.PreservingPath σ P α j G H ∧
      ConcreteMixed.catalogue.IsClosed H ∧ RawClosure.Good H ∧
      H.holds σ P α j ∧ H.EvaluatedInvariant σ P α j ∧ H.UnderlyingStable σ P ∧
      n ≤ FaithfulClosure.rank ConcreteMixed.catalogue G ∧
      ConcreteMixed.literalCurrent H ⊆ ConcreteMixed.literalLabels F k := by
  obtain ⟨H, n, path, hc, hg, hh, hiH, hstH, hb, _, hpool⟩ :=
    RawClosure.rank_zero_satisfied_closed_extension F G k hz hG good σ P α j hs hi hst
  exact ⟨H, n, path, hc, hg, hh, hiH, hstH, hb, hpool⟩

end STLTableau.Section3
