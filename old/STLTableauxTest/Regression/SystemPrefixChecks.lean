import STLTableauxArchive.Automata.Execution.PrelimExecution
import STLTableauxTest.Regression.SynchronizationPrefixAudit
import STLTableauxTest.Regression.UnobservedSuffixChecks

namespace SynchronizationPrefixAudit

theorem system_prefix : H.IsPrelimPrefix σ := ⟨shortExecution⟩

end SynchronizationPrefixAudit

namespace UnobservedSuffixChecks

theorem observed_prefix : H.IsPrelimPrefix σ := ⟨e⟩

end UnobservedSuffixChecks

run_elab do
  for name in #[``SynchronizationPrefixAudit.system_prefix,
      ``UnobservedSuffixChecks.observed_prefix] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"
