import STLTableaux.ModelChecking.Preprocessing.NormalizedInputPreservation

open STLTableau
open STLTableau.Section4.Finiteness

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Section3.TransitionForm.normalize_normalizedReady,
      ``Section3.ConcreteMixed.branch_normalizedReady,
      ``SafeNormalization.normalizedReady,
      ``normalizedReady_current_not_false] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
