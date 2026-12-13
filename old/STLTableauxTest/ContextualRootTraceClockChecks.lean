/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.RootTraceClockIndependence

open STLTableau.Section3 STLTableau.Section4.Finiteness

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``ConcreteContextual.branch_free_subset, ``ConcreteContextual.closure_freeClocks_subset,
      ``derives_freeClocks_subset, ``derives_iff_freeDerives,
      ``finiteRootTableau_initial_freeClocks_empty,
      ``finiteRootTableau_fullTrace_closed, ``finiteRootTableau_trace_closed,
      ``finiteRootTableau_recognizes_of_one_trace,
      ``finiteRootTableau_recognizes_of_clock_schedule,
      ``finiteRootTableau_recognizes_of_realGuards] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
