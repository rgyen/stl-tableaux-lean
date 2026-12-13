import STLTableauxArchive.Automata.Recognition.ExecutionPathTiming

open STLTableau STLTableau.Section4

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Tableau.ExecutionPathWitness.timing,
      ``Tableau.TimedPath.total_duration, ``Tableau.TimedPath.frame_count,
      ``Tableau.execution_accepting_timed_path] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
