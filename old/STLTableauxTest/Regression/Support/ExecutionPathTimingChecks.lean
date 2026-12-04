import STLTableauxArchive.Automata.Recognition.Support.ExecutionPathTiming

open STLTableau STLTableau.Section4

-- One positive flow, one stationary frame, and another positive flow.
example : (fun i : Fin 4 => Tableau.residenceBoundary [1, 0, 1] i.val) = ![0, 1, 1, 2] := by
  funext i
  fin_cases i <;> norm_num [Tableau.residenceBoundary]

-- The middle singleton contributes zero elapsed time.
example : Tableau.residenceBoundary [1, 0, 1] 2 -
    Tableau.residenceBoundary [1, 0, 1] 1 = 0 := by
  norm_num [Tableau.residenceBoundary]

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Tableau.residenceBoundary_step, ``Tableau.residenceBoundary_monotone] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
