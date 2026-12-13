import STLTableauxArchive.ModelChecking.Preprocessing.NormalizedInputConsequences
import old.STLTableauxTest.Regression.PrelimPartitionConnectionChecks
import STLTableauxArchive.ModelChecking.ModelCheckingConverse
import STLTableauxArchive.ModelChecking.ModelCheckingNegation
import STLTableauxArchive.ModelChecking.RobustModelChecking
import STLTableauxArchive.ModelChecking.FinalRobustModelChecking

namespace PrelimPartitionConnectionChecks
open STLTableau STLTableau.HybridAutomaton

open STLTableau.Section4 STLTableau.Section4.Finiteness

theorem continuous_flows : H.ContinuousFlows := by
  intro q r γ evolves
  apply continuous_pi
  intro x
  have same : (fun t => γ t x) = fun t => γ ⟨0, by simp⟩ x + t.val := by
    funext t
    exact (evolves t).1 x
  rw [same]
  exact continuous_const.add continuous_subtype_val

def p : AtomicProposition Unit := ⟨1, fun _ => (), fun v => v 0, .ge⟩
def root : Formula.NormalizedInput Unit := ⟨.atom p, .atom p⟩
noncomputable def T := withEmptyContinuation (Clock := Nat) Set.univ root
theorem ready : T.TranslationReady :=
  withEmptyContinuation_ready _ _
    (finiteRootTableau_translationReady Set.univ Set.finite_univ root.val (by simp))

theorem atom_true (t : σ.Time) : σ.Satisfies root.val t := by
  change (if t.val < 1 then t.val else t.val + 1) ≥ 0
  split_ifs
  · exact t.property.1
  · linarith [t.property.1]

theorem stable : σ.StablePartition root.val R := by
  intro i χ sub t u ht hu
  cases sub
  exact iff_of_true (atom_true t) (atom_true u)

/-- Construct a product goal from the stable partition of the two-flow
system execution. -/
theorem actual_finite_product_goal :
    ∃ aug, T.systemSignal aug = σ ∧
      (T.systemTableauAutomaton (H.boundedZeroTimeExtension 1) ready σ.horizon).PrelimReachesState
        aug
        (T.systemTableauGoal (H.boundedZeroTimeExtension 1) ready σ.horizon) := by
  apply finite_systemTableau_prefix_of_stable (Clock := Nat)
    Set.univ root H Set.finite_univ (by simp) σ e full rfl 1 bounded
    continuous_flows _ _ R stable (atom_true _)
  · intro a sub
    cases sub
    exact continuous_apply (0 : Fin 1)
  · intro a sub
    cases sub
    rfl

def rawNegative : Formula Unit := .atom { p with relation := .lt }

theorem raw_normalized_root :
    (Formula.neg rawNegative).normalizeForTableau = root.val := rfl

theorem raw_normalized_ready :
    (Formula.neg rawNegative).normalizeForTableau.NormalizedReady := .atom p

theorem actual_raw_violation :
    ¬ σ.Satisfies rawNegative ⟨0, le_rfl, σ.horizon_pos⟩ := by
  change ¬ (if (0 : ℝ) < 1 then 0 else 0 + 1) < 0
  norm_num

set_option maxHeartbeats 800000 in
/-- The violation of the raw formula yields a product goal for its
normalized negation. -/
theorem actual_raw_violation_product_goal :
    ∃ aug, T.systemSignal aug = σ ∧
      (T.systemTableauAutomaton (H.boundedZeroTimeExtension 1) ready σ.horizon).PrelimReachesState
        aug (T.systemTableauGoal (H.boundedZeroTimeExtension 1) ready σ.horizon) := by
  exact normalized_violation_product_prefix (Clock := Nat) Set.univ rawNegative
    raw_normalized_ready H Set.finite_univ (by simp) σ e full rfl 1 bounded
    continuous_flows
    (by intro a sub; cases sub; exact continuous_apply (0 : Fin 1))
    (by intro a sub; cases sub; rfl) ⟨R, stable⟩ actual_raw_violation

set_option maxHeartbeats 800000 in
theorem actual_product_implies_raw_violation :
    ∃ aug, T.systemSignal aug = σ ∧
      (H.boundedZeroTimeExtension 1).IsPrelimPrefix (T.systemSignal aug) ∧
      ¬ (T.systemSignal aug).Satisfies rawNegative
        ⟨0, le_rfl, (T.systemSignal aug).horizon_pos⟩ := by
  obtain ⟨aug, proj, reached⟩ := actual_raw_violation_product_goal
  have horizon : aug.horizon = σ.horizon := congrArg FiniteSignal.horizon proj
  have reachedH :
      (T.systemTableauAutomaton (H.boundedZeroTimeExtension 1) ready aug.horizon).PrelimReachesState
        aug (T.systemTableauGoal (H.boundedZeroTimeExtension 1) ready aug.horizon) := by
    rw [horizon]
    exact reached
  obtain ⟨system, violation⟩ := normalized_negation_product_goal (Clock := Nat)
    Set.univ rawNegative raw_normalized_ready (H.boundedZeroTimeExtension 1)
    Set.finite_univ (by simp) aug reachedH
  exact ⟨aug, proj, system, violation⟩

set_option maxHeartbeats 800000 in
theorem actual_no_goal_implies_raw_truth :
    (¬ ∃ aug, T.systemSignal aug = σ ∧
      (T.systemTableauAutomaton (H.boundedZeroTimeExtension 1) ready σ.horizon).PrelimReachesState
        aug (T.systemTableauGoal (H.boundedZeroTimeExtension 1) ready σ.horizon)) →
      σ.Satisfies rawNegative ⟨0, le_rfl, σ.horizon_pos⟩ := by
  exact normalized_negation_no_goal_satisfies (Clock := Nat) Set.univ rawNegative
    raw_normalized_ready H Set.finite_univ (by simp) σ e full rfl 1 bounded
    continuous_flows
    (by intro a sub; cases sub; exact continuous_apply (0 : Fin 1))
    (by intro a sub; cases sub; rfl) ⟨R, stable⟩

def robustAtom : AtomicProposition Unit :=
  ⟨1, fun _ => (), fun v => v 0 - 1, .ge⟩
def robustProperty : Formula Unit := .neg (.atom robustAtom)

theorem robust_normalized_root :
    (Formula.neg (robustProperty.thresholdShift 1)).normalizeForTableau = root.val := by
  have functions : (fun v : Fin 1 → ℝ => (v 0 - 1) - -(1 : ℝ)) =
      (fun v : Fin 1 → ℝ => v 0) := by funext v; ring
  change Formula.atom ⟨1, (fun _ => ()), (fun v => (v 0 - 1) - -(1 : ℝ)), .ge⟩ =
    Formula.atom p
  rw [functions]
  rfl

theorem robust_normalized_ready :
    (Formula.neg (robustProperty.thresholdShift 1)).normalizeForTableau.NormalizedReady := by
  rw [robust_normalized_root]
  exact root.property

theorem robust_nonStrict : ∀ atom, Formula.IsSubformula (.atom atom) robustProperty →
    atom.relation = .ge := by
  intro atom sub
  cases sub with
  | neg sub => cases sub; rfl

set_option maxHeartbeats 1200000 in
/-- A goal of the composed automaton gives a robustness upper bound of 1 on
the full system trajectory using the Boolean-equivalent normalized negation. -/
theorem actual_numeric_robust_counterexample :
    H.IsPrelimTrajectory σ ∧
      σ.Robustness robustProperty ⟨0, le_rfl, σ.horizon_pos⟩ ≤ (1 : EReal) := by
  have bridge : ∀ aug : FiniteSignal T.CompositionVar,
      (T.systemTableauAutomaton (H.boundedZeroTimeExtension 1) ready aug.horizon).PrelimReachesState
        aug (T.systemTableauGoal (H.boundedZeroTimeExtension 1) ready aug.horizon) →
      (H.boundedZeroTimeExtension 1).IsPrelimPrefix (T.systemSignal aug) ∧
        (T.systemSignal aug).Robustness robustProperty
          ⟨0, le_rfl, (T.systemSignal aug).horizon_pos⟩ ≤ (1 : EReal) := by
    have roots : (⟨(Formula.neg (robustProperty.thresholdShift 1)).normalizeForTableau,
        robust_normalized_ready⟩ : Formula.NormalizedInput Unit) = root :=
      Subtype.ext robust_normalized_root
    let U := withEmptyContinuation (Clock := Nat) Set.univ
      (⟨(Formula.neg (robustProperty.thresholdShift 1)).normalizeForTableau,
        robust_normalized_ready⟩ : Formula.NormalizedInput Unit)
    have all : ∀ h : U.TranslationReady, ∀ aug : FiniteSignal U.CompositionVar,
        (U.systemTableauAutomaton (H.boundedZeroTimeExtension 1) h aug.horizon).PrelimReachesState
          aug (U.systemTableauGoal (H.boundedZeroTimeExtension 1) h aug.horizon) →
        (H.boundedZeroTimeExtension 1).IsPrelimPrefix (U.systemSignal aug) ∧
          (U.systemSignal aug).Robustness robustProperty
            ⟨0, le_rfl, (U.systemSignal aug).horizon_pos⟩ ≤ (1 : EReal) := by
      intro h aug
      exact robust_product_goal_counterexample (Clock := Nat) Set.univ robustProperty 1
        robust_normalized_ready (H.boundedZeroTimeExtension 1) Set.finite_univ
        (by simp [robust_normalized_root]) robust_nonStrict aug
    have graph : U = T := congrArg (withEmptyContinuation (Clock := Nat) Set.univ) roots
    rw [graph] at all
    exact all ready
  obtain ⟨aug, projection, reached⟩ := actual_finite_product_goal
  have horizon : aug.horizon = σ.horizon := congrArg FiniteSignal.horizon projection
  have reachedH :
      (T.systemTableauAutomaton (H.boundedZeroTimeExtension 1) ready aug.horizon).PrelimReachesState
        aug (T.systemTableauGoal (H.boundedZeroTimeExtension 1) ready aug.horizon) := by
    rw [horizon]
    exact reached
  have numeric := (bridge aug reachedH).2
  refine ⟨⟨e, full⟩, ?_⟩
  rw [projection] at numeric
  exact numeric

theorem robust_final_input_eq : Formula.robustCounterInput robustProperty 1 = root := by
  apply Subtype.ext
  change (Formula.eliminateFalsity
    (Formula.neg (robustProperty.thresholdShift 1)).normalizeForTableau
    (Formula.mixedReady_normalizeForTableau _)).val.closeNonStrictAtoms = root.val
  rw [Formula.eliminateFalsity_eq_of_normalizedReady _ _ robust_normalized_ready,
    robust_normalized_root]
  rfl

noncomputable def finalT :=
  withEmptyContinuation (Clock := Nat) Set.univ (Formula.robustCounterInput robustProperty 1)

theorem final_ready : finalT.TranslationReady :=
  withEmptyContinuation_ready _ _
    (finiteRootTableau_translationReady Set.univ Set.finite_univ _ (by simp))

theorem robust_functions : ∀ atom, Formula.IsSubformula (.atom atom) robustProperty →
    Continuous atom.function := by
  intro atom sub
  cases sub with
  | neg sub => cases sub; exact (continuous_apply (0 : Fin 1)).sub continuous_const

theorem final_finiteVariability :
    σ.HasFiniteVariability (Formula.robustCounterInput robustProperty 1).val := by
  rw [robust_final_input_eq]
  exact ⟨R, stable⟩

theorem strengthening_violated :
    ¬ σ.Satisfies (robustProperty.thresholdShift 1) ⟨0, le_rfl, σ.horizon_pos⟩ := by
  change ¬ ¬ ((if (0 : ℝ) < 1 then 0 else 0 + 1) - 1 - -(1 : ℝ)) ≥ 0
  norm_num

set_option maxHeartbeats 1200000 in
/-- Construct a product goal using `robustCounterInput` for robustness threshold 1. -/
theorem actual_final_product_goal :
    ∃ aug, finalT.systemSignal aug = σ ∧
      PrelimReachesState
        (finalT.systemTableauAutomaton (H.boundedZeroTimeExtension 1) final_ready σ.horizon) aug
        (finalT.systemTableauGoal (H.boundedZeroTimeExtension 1) final_ready σ.horizon) := by
  exact final_robust_product_prefix_of_violation (Clock := Nat) Set.univ robustProperty 1
    H Set.finite_univ (by simp) robust_nonStrict robust_functions σ e full rfl 1 bounded
    continuous_flows final_finiteVariability strengthening_violated

set_option maxHeartbeats 1200000 in
/-- With `robustCounterInput`, a goal of the composed automaton yields a
robustness upper bound on the full system trajectory. -/
theorem actual_final_robust_counterexample :
    H.IsPrelimTrajectory σ ∧
      σ.Robustness robustProperty ⟨0, le_rfl, σ.horizon_pos⟩ ≤ (1 : EReal) := by
  obtain ⟨aug, projection, reached⟩ := actual_final_product_goal
  have horizon : aug.horizon = σ.horizon := congrArg FiniteSignal.horizon projection
  have reachedH :
      PrelimReachesState
        (finalT.systemTableauAutomaton (H.boundedZeroTimeExtension 1) final_ready aug.horizon) aug
        (finalT.systemTableauGoal (H.boundedZeroTimeExtension 1) final_ready aug.horizon) := by
    rw [horizon]
    exact reached
  obtain ⟨system, numeric⟩ := final_robust_goal_on_source_trajectory (Clock := Nat)
    Set.univ robustProperty 1 (H.boundedZeroTimeExtension 1) Set.finite_univ (by simp)
    robust_nonStrict σ (e.inZeroTimeExtension H 1) full aug projection reachedH
  exact ⟨(H.boundedZeroTimeExtension_trajectory_iff 1 σ).mp system, numeric⟩

set_option maxHeartbeats 1200000 in
theorem actual_final_no_goal_lower_bound :
    (¬ ∃ aug, finalT.systemSignal aug = σ ∧
      PrelimReachesState
        (finalT.systemTableauAutomaton (H.boundedZeroTimeExtension 1) final_ready σ.horizon) aug
        (finalT.systemTableauGoal (H.boundedZeroTimeExtension 1) final_ready σ.horizon)) →
      (1 : EReal) ≤ σ.Robustness robustProperty ⟨0, le_rfl, σ.horizon_pos⟩ := by
  exact final_robust_no_goal_lower_bound (Clock := Nat) Set.univ robustProperty 1 H
    Set.finite_univ (by simp) robust_nonStrict robust_functions σ e full rfl 1 bounded
    continuous_flows final_finiteVariability

theorem truth_final_input_eq :
    (Formula.robustCounterInput (Formula.truth : Formula Unit) 1).val =
      .atom Formula.falseAtom := by
  have spec := Formula.eliminateFalsity_spec
    (Formula.neg ((Formula.truth : Formula Unit).thresholdShift 1)).normalizeForTableau
    (Formula.mixedReady_normalizeForTableau _)
  change Formula.FalsityElimination Formula.falsity _ at spec
  have unique : ∀ ψ : Formula Unit, Formula.FalsityElimination Formula.falsity ψ →
      ψ = .atom Formula.falseAtom := by
    intro ψ h
    cases h
    rfl
  have equal := unique _ spec
  change (Formula.eliminateFalsity _ _).val.closeNonStrictAtoms = _
  rw [equal]
  rfl

noncomputable def truthT :=
  withEmptyContinuation (Clock := Nat) Set.univ
    (Formula.robustCounterInput (Formula.truth : Formula Unit) 1)

theorem truth_ready : truthT.TranslationReady :=
  withEmptyContinuation_ready _ _
    (finiteRootTableau_translationReady Set.univ Set.finite_univ _ (by simp))

theorem truth_finiteVariability :
    σ.HasFiniteVariability (Formula.robustCounterInput (Formula.truth : Formula Unit) 1).val := by
  rw [truth_final_input_eq]
  refine ⟨R, ?_⟩
  intro i ψ sub t u ht hu
  cases sub
  change ((-1 : ℝ) ≥ 0) ↔ ((-1 : ℝ) ≥ 0)
  rfl

set_option maxHeartbeats 1200000 in
theorem actual_truth_no_goal :
    ¬ ∃ aug, truthT.systemSignal aug = σ ∧
      PrelimReachesState
        (truthT.systemTableauAutomaton (H.boundedZeroTimeExtension 1) truth_ready σ.horizon) aug
        (truthT.systemTableauGoal (H.boundedZeroTimeExtension 1) truth_ready σ.horizon) := by
  rintro ⟨aug, projection, reached⟩
  have horizon : aug.horizon = σ.horizon := congrArg FiniteSignal.horizon projection
  have reachedH :
      PrelimReachesState
        (truthT.systemTableauAutomaton (H.boundedZeroTimeExtension 1) truth_ready aug.horizon) aug
        (truthT.systemTableauGoal (H.boundedZeroTimeExtension 1) truth_ready aug.horizon) := by
    rw [horizon]
    exact reached
  have numeric := (final_robust_product_goal_counterexample (Clock := Nat)
    Set.univ (Formula.truth : Formula Unit) 1 (H.boundedZeroTimeExtension 1)
    Set.finite_univ (by simp) (by intro a sub; cases sub) aug reachedH).2
  change (⊤ : EReal) ≤ (1 : EReal) at numeric
  exact (not_le_of_gt (EReal.coe_lt_top 1)) numeric

set_option maxHeartbeats 1200000 in
/-- Absence of a goal of the composed automaton gives the robustness lower bound
for the truth formula. -/
theorem actual_truth_no_goal_lower_bound :
    (1 : EReal) ≤ σ.Robustness (Formula.truth : Formula Unit)
      ⟨0, le_rfl, σ.horizon_pos⟩ := by
  exact final_robust_no_goal_lower_bound (Clock := Nat) Set.univ Formula.truth 1 H
    Set.finite_univ (by simp) (by intro a sub; cases sub) (by intro a sub; cases sub)
    σ e full rfl 1 bounded continuous_flows truth_finiteVariability actual_truth_no_goal

run_elab do
  for name in #[``actual_finite_product_goal,
      ``raw_normalized_root, ``raw_normalized_ready, ``actual_raw_violation,
      ``actual_raw_violation_product_goal, ``actual_product_implies_raw_violation,
      ``actual_no_goal_implies_raw_truth, ``robust_normalized_root,
      ``robust_normalized_ready, ``robust_nonStrict,
      ``actual_numeric_robust_counterexample, ``robust_final_input_eq, ``robust_functions,
      ``final_finiteVariability, ``strengthening_violated, ``actual_final_product_goal,
      ``actual_final_robust_counterexample, ``actual_final_no_goal_lower_bound,
      ``truth_final_input_eq, ``truth_finiteVariability, ``actual_truth_no_goal,
      ``actual_truth_no_goal_lower_bound] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"

end PrelimPartitionConnectionChecks

run_elab do
  let name := ``STLTableau.FiniteSignal.robustness_le_of_not_satisfies_strengthening
  for ax in ← Lean.collectAxioms name do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in {name}"
