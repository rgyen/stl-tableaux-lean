/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Automata.Translation.ContextualInitialGuards

open STLTableau.Section4.Finiteness

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``derives_closed_input_guards_empty, ``finiteRootTableau_initial_guards_empty,
      ``STLTableau.Section3.ConcreteContextual.branch_current_guards_empty,
      ``STLTableau.Section3.ConcreteContextual.closure_current_guards_eq] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
