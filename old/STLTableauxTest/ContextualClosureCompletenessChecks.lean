/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableauxArchive.Finiteness.ContextualAcceptingPaths
import STLTableauxArchive.Finiteness.ContextualSimplifiedTableauPaths

/-! Interface and axiom checks for contextual closure selection and its accepting paths. -/
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[
    ``STLTableau.Section3.FaithfulClosure.preserving_step,
    ``STLTableau.Section3.FaithfulClosure.satisfied_closure_exists,
    ``STLTableau.Section3.FaithfulClosure.preserving_step_free,
    ``STLTableau.Section3.FaithfulClosure.satisfied_closure_exists_free,
    ``STLTableau.Section4.Generated.generator_path_exists,
    ``STLTableau.Section4.Generated.generator_path_exists_with_closure,
    ``STLTableau.Section4.Generated.initial_run_exists,
    ``STLTableau.Section4.Generated.recognizes_of_formula,
    ``STLTableau.Section4.Generated.recognizes_of_satisfied_closed_generator,
    ``STLTableau.Section4.Finiteness.original_satisfied_run_of_formula,
    ``STLTableau.Section4.Finiteness.step1_satisfied_accepting_iff,
    ``STLTableau.Section4.Finiteness.origin_certified_path_of_original_run,
    ``STLTableau.Section4.Finiteness.uniform_root_path_of_original_run,
    ``STLTableau.Section4.Finiteness.allocated_root_path_of_original_run,
    ``STLTableau.Section4.Finiteness.finiteRootTableau_accepting_path_of_original_run,
    ``STLTableau.Section3.SyntacticallySubsumed.next_fix_of_subsumed,
    ``STLTableau.Section3.SyntacticallySubsumed.alphaNext,
    ``STLTableau.Section3.ConcreteContextual.ruleClosed_alphaNext,
    ``STLTableau.Section3.ConcreteContextual.ruleClosed_alphaNext_iff,
    ``STLTableau.Section3.ConcreteContextual.rank_alphaNext,
    ``STLTableau.Section4.Finiteness.originalGenerator_trim_rename,
    ``STLTableau.Section4.Finiteness.path_of_local_extensions] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on an unapproved axiom: {ax}"
