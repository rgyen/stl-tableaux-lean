import STLTableauxArchive.Semantics.BoundedJudgementEquivalences
import STLTableauxArchive.Rules.Merging.OverlapMerge
import STLTableauxArchive.Automata.Execution.HybridAutomata
import STLTableauxArchive.Rules.Merging.ConnectedMergeTransport
import STLTableauxArchive.Rules.Merging.ConnectedDeferMerge
import STLTableauxArchive.Rules.Unbounded.Unbounded

/-! Interface and axiom checks for fixed-horizon input compilation. -/
#check STLTableau.HorizonInput.compile_correct
#check STLTableau.HorizonInput.compile_ready

#print axioms STLTableau.HorizonInput.compile_correct
#print axioms STLTableau.HorizonInput.compile_ready

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``STLTableau.HorizonInput.compile_correct,
      ``STLTableau.HorizonInput.compile_ready] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on an unapproved axiom: {ax}"

#check STLTableau.HybridAutomaton.IsTrajectory

#print axioms STLTableau.merge_at

run_elab do
  for name in #[``STLTableau.UnboundedClocked.merge_at,
      ``STLTableau.Section3.connectedMergeCondition_elapse_iff,
      ``STLTableau.Section3.Predicate.predicate_merge_connected_after_elapse,
      ``STLTableau.Section3.ConnectedDefer.predicates_merge] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"

#print axioms STLTableau.conj_idem
#print axioms STLTableau.reset_conj_reset_equiv_union
#print axioms STLTableau.reset_conj_nested_equiv_union
