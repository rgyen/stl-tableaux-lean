import STLTableaux.Tableau.Support.FreeClockRestriction
import STLTableaux.Finiteness.Correctness.JudgementTraceFreeSupport

open STLTableau.Section3 STLTableau.Section4.Finiteness

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``StateForm.restrictFree_freeClocks_subset,
      ``StateForm.restrictFree_components, ``TransitionForm.restrictFree_freeClocks_subset,
      ``TransitionForm.restrictFree_subsumed, ``ComponentsIncluded.restrictFree_target,
      ``SyntacticallySubsumed.restrictFree_target,
      ``ordinaryTrace_free_subset_fullTrace] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
