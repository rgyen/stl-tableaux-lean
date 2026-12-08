import STLTableauxArchive.Automata.Translation.Support.InitialClockSupport
import STLTableauxArchive.Closure.Support.ClosureGuardSupport

open STLTableau.Section4.Finiteness

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``closed_initial_guards_empty,
      ``closed_initial_body_reset,
      ``STLTableau.Section3.ClosureCatalogue.IsClosure.current_guards_eq] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
