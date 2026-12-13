/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableauxArchive.Finiteness.AllocatedRootPaths
import STLTableauxArchive.Finiteness.RevisedRunFinitePath
import STLTableauxArchive.Finiteness.UniformRootPath

open STLTableau.Section4.Finiteness

#check origin_certified_path_of_formula
#check uniform_root_accepting_path
#check uniform_root_path_of_formula
#check allocated_root_accepting_path
#check allocated_root_path_of_formula
#check finiteRootTableau_accepting_path_of_revised_run
#print axioms uniform_root_path_of_formula
#print axioms allocated_root_path_of_formula
#print axioms allocated_root_accepting_path
#print axioms allocated_root_path_of_satisfied_run
#print axioms allocated_path_of_resolved_steps
#print axioms finiteRootTableau_accepting_path_of_revised_run
#check initial_accepting_path_of_invariant_steps
#check initial_accepting_path_of_nonempty_steps
#print axioms initial_accepting_path_of_invariant_steps
#print axioms initial_accepting_path_of_nonempty_steps

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[
    ``origin_certified_path_of_formula,
    ``uniform_root_accepting_path,
    ``uniform_root_path_of_formula,
    ``finiteRootTableau_accepting_path_of_revised_run,
    ``allocated_root_accepting_path,
    ``allocated_root_path_of_formula,
    ``allocated_root_path_of_satisfied_run,
    ``allocated_path_of_resolved_steps,
    ``initial_accepting_path_of_nonempty_steps,
    ``initial_accepting_path_of_invariant_steps] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
