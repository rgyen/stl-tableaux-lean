import STLTableauxArchive.Finiteness.JudgementPathLifting

open STLTableau.Section4.Finiteness.JudgementTableau

#check valid_forward
#check run_forward
#check accepting_forward
#print axioms valid_forward
#print axioms run_forward
#print axioms accepting_forward

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``exists_generator_lift_valid, ``exists_generator_lift_accepting_run,
      ``recognizes_iff_generator_pairs] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
