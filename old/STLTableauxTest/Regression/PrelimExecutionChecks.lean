import STLTableauxTest.Regression.PrelimExecutionChecks
import STLTableauxArchive.Automata.Execution.PrelimExecution

namespace PrelimExecutionChecks
open STLTableau STLTableau.HybridAutomaton

noncomputable def early : H.PrelimExecution constantSignal :=
  oneFlow constantSignal 1 (by norm_num) (by norm_num [constantSignal]) (fun _ _ => rfl)

example : H.PrelimReaches constantSignal {()} :=
  early.reaches_of_final_mode rfl

example : atHorizon.boundary atHorizon.lastIndex.castSucc < constantSignal.horizon :=
  atHorizon.entry_lt_horizon _

example : prefixOnly.finalState.val.2 () = 0 := rfl
end PrelimExecutionChecks

run_elab do
  let name := ``STLTableau.HybridAutomaton.PrelimExecution.entry_lt_horizon
  for ax in ← Lean.collectAxioms name do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in {name}"
