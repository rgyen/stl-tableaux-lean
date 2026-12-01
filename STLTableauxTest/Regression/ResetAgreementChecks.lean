import STLTableaux.Automata.Translation.TableauAutomata

open STLTableau STLTableau.Section4

/-- Equal post-reset values do not justify moving a guard across that reset.
The last incoming guard must still be checked at the shortcut source. -/
theorem reset_equality_does_not_preserve_guard :
    Tableau.realComparison .ge (1 : ℝ) 1 ∧
    ¬ Tableau.realComparison .ge (0 : ℝ) 1 := by
  norm_num [Tableau.realComparison]

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← Lean.collectAxioms ``reset_equality_does_not_preserve_guard do
    unless allowed.contains ax do
      throwError "reset_equality_does_not_preserve_guard uses unapproved axiom {ax}"
