/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableaux

/-! These examples use the finite tableau and model checking results through
`import STLTableaux`. -/
open STLTableau STLTableau.Section4.RawFiniteness

example {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]
    (X : Set Var) (root : Formula Var) :
    (finiteTableau (Clock := Clock) X root).states.Finite :=
  finiteTableau_states_finite X root

example {Var : Type*} (φ : Formula Var) (σ : FiniteSignal Var) (t : σ.Time) :
    σ.Satisfies φ.normalizeForTableau t ↔ σ.Satisfies φ t :=
  Formula.satisfies_normalizeForTableau φ σ t

-- Theorem 5.7 and Corollary 5.8 for ordinary goal reachability.
#check STLTableau.Section4.RawFiniteness.hat_model_checking
#check STLTableau.Section4.RawFiniteness.hat_robust_model_checking

-- The canonical raw reduction used by the composed monitor.
#check STLTableau.Section4.RawFiniteness.canonical_model_checking
#check STLTableau.Section4.RawFiniteness.canonical_robust_model_checking

run_elab do
  let env ← Lean.getEnv
  for name in #[
      `canonicalReady,
      `canonical_goal_formula,
      `canonical_goal_of_formula,
      `canonical_bounded_goal_formula,
      `canonical_no_goal_excludes_formula,
      `canonical_negation_goal,
      `canonical_negation_no_goal,
      `canonical_model_checking,
      `canonical_robust_goal_upper_bound,
      `canonical_robust_bounded_goal_upper_bound,
      `canonical_robust_no_goal_lower_bound,
      `canonical_robust_model_checking,
      `final_robust_product_goal_counterexample,
      `final_robust_goal_on_source_trajectory,
      `final_robust_product_prefix_of_violation,
      `final_robust_no_goal_lower_bound,
      `finite_systemTableau_prefix_of_stable,
      `finite_systemTableau_prefix_of_finiteVariability,
      `finite_systemTableau_no_goal_excludes_root,
      `empty_systemTableau_goal_recognizes,
      `empty_systemTableau_goal_formula,
      `finite_systemTableau_goal_formula,
      `finite_systemTableau_goal_exists,
      `empty_systemTableau_full_goal_formula,
      `finite_systemTableau_full_goal_formula,
      `finite_systemTableau_full_goal_exists,
      `normalized_negation_recognizes_iff,
      `normalized_negation_recognition_sound,
      `normalized_negation_product_goal,
      `normalized_negation_full_product_goal,
      `normalized_violation_product_prefix,
      `normalized_negation_no_goal_satisfies,
      `robust_product_goal_counterexample,
      `robust_no_goal_lower_bound,
      `finite_systemTableau_goal_on_source_trajectory] do
    let archived := `STLTableau.Section4.Finiteness ++ name
    if env.contains archived then
      throwError "Default import exposes an archived model-checking declaration: {archived}"
