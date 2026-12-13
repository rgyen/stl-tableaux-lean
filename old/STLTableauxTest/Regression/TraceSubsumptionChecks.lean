import STLTableauxArchive.Tableau.Traces.TraceSubsumption

open STLTableau.Section4

run_elab do
  for name in #[``Trace.ScopePreservingSubsumed.sound, ``Generated.atomic_trace_subsumed_fullTrace] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"
