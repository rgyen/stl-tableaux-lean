/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.ModelChecking.Reduction.PhysicalHatModelChecking
import STLTableaux.ModelChecking.Reduction.HatModelChecking

/-! Inspect proof dependencies as well as statements. Import both graphs
so that the audit also detects accidental use of the symbolic reduction. -/
private partial def proofDependencies (env : Lean.Environment) (name : Lean.Name)
    (seen : Lean.NameSet := {}) : Lean.NameSet := Id.run do
  if seen.contains name then return seen
  let mut seen := seen.insert name
  let publicName := (Lean.privateToUserName? name).getD name
  if !publicName.toString.startsWith "STLTableau." then return seen
  if let some info := env.find? name then
    let mut deps := info.type.getUsedConstants
    if let some value := info.value? (allowOpaque := true) then
      deps := deps ++ value.getUsedConstants
    for dep in deps do
      seen := proofDependencies env dep seen
  return seen

namespace STLTableau.Section4.Compact.HA
run_elab do
  let checked := #[``graph_translationReady, ``graph_initial_nonterminal,
    ``graph_edge_normalizedReady, ``graph_initial_normalizedReady, ``graph_no_final_edge,
    ``suffix_reads, ``graph_trace_closed, ``graph_sound, ``horizon_step_is_last,
    ``canonical_translation_correctness, ``ordinary_translation_correctness,
    ``formula_on_every_full_signal_extension, ``canonical_model_checking,
    ``canonical_robust_model_checking, ``hat_of_canonical, ``hat_path_formula,
    ``hat_goal_formula, ``hat_model_checking, ``hat_robust_model_checking,
    ``shared, ``private_clocks, ``dimensions, ``physical_bounds, ``exact_saving,
    ``bounded_hat_model_checking, ``bounded_hat_robust_model_checking]
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"
  Lean.logInfo m!"Physical Section 5: {checked.size} results, standard axioms only."
  for name in #[``bounded_hat_model_checking, ``bounded_hat_robust_model_checking] do
    let deps := proofDependencies (← Lean.getEnv) name
    for req in #[``Compact.graph, ``Compact.actual_support, ``Compact.transport,
        ``Compact.compatible,
        ``Compact.total, ``Compact.recover, ``Compact.complete,
        ``graph_translationReady, ``graph_trace_closed, ``suffix_reads,
        ``canonical_translation_correctness, ``Tableau.canonicalAutomaton,
        ``Tableau.canonical_forward_with_system, ``Tableau.hatProduct,
        ``Tableau.hat_extends_of_source_system, ``Tableau.canonical_of_hat_path,
        ``Tableau.HatReaches, ``physical_bounds, ``dimensions] do
      unless deps.contains req do
        throwError "{name} missing {req}"
    for old in #[``RawFiniteness.canonical_translation_correctness,
        ``RawFiniteness.hat_model_checking, ``RawFiniteness.hat_robust_model_checking,
        ``RawFiniteness.canonical_model_checking, ``RawFiniteness.canonical_robust_model_checking,
        ``RawFiniteness.finiteTableau_trace_closed, ``RawFiniteness.finiteTableau_translationReady,
        ``RawFiniteness.finiteTableau_recognizes_iff, ``RawFiniteness.finiteTableau_complete] do
      if deps.contains old then
        throwError "{name} uses symbolic Section 5 result {old}"
    Lean.logInfo m!"{name}: checked physical translation, counts and goal reachability."
end STLTableau.Section4.Compact.HA
