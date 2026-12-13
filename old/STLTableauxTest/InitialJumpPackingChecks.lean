import STLTableauxTest.Regression.InitialJumpSynchronizationChecks
import STLTableauxArchive.Automata.Recognition.ProjectedFlowWord

namespace InitialJumpSynchronizationChecks
open STLTableau STLTableau.HybridAutomaton

/- This example assembles the observed flows into a `FlowWord`. -/
namespace Packing
open STLTableau.Section4
def T : Tableau Unit Unit Bool where
  realVariables := Set.univ
  clocks := ∅
  states := Set.univ
  edges := ∅
  initial := ∅
  final := ∅
  label := fun _ => ∅
  label_atomic := fun _ _ h => h.elim

def A : HybridAutomaton T.states (EdgeLabel Unit) T.TypedVar where
  modes_finite := inferInstance
  variables_finite := inferInstance
  edge := Set.univ
  initial := Set.univ
  invariant := Set.univ
  flow := fun _ _ v => v = fun _ => 0
  trajectory_closed := HybridFlow.Closed.of_rebase_add _ _
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
  jump := fun _ _ _ => True

noncomputable def before : A.State :=
  ⟨(⟨false, Set.mem_univ _⟩, fun x => if x = T.bit then 1 else 0), Set.mem_univ _⟩
def after : A.State := ⟨(⟨true, Set.mem_univ _⟩, fun _ => 0), Set.mem_univ _⟩
theorem jump : A.DiscreteStep before after :=
  ⟨⟨(before.val.1, ⟨∅, Set.finite_empty, ClockResetSet.empty⟩, after.val.1), Set.mem_univ _⟩,
    rfl, rfl, trivial⟩

def piece : T.FlowPiece A zeroSignal where
  left := 0
  duration := 1
  positive := by norm_num
  start := after
  finish := after
  curve := fun _ _ => 0
  flow := ⟨rfl, rfl, rfl, fun _ => ⟨rfl, Set.mem_univ _⟩⟩
  obs := fun _ _ _ _ _ => rfl

theorem packed_initial_bit :
    ∃ aug, T.TypedProjectsTo aug zeroSignal ∧
      ∃ e : A.PrelimExecution aug,
        e.initialState = before ∧ e.start ⟨0, e.nonempty⟩ = after ∧
        aug.value ⟨0, le_rfl, aug.horizon_pos⟩ T.bit = 0 ∧
        (∀ t : aug.Time, aug.value t T.bit = 0) := by
  have word : T.FlowWord A zeroSignal after 0 after 1 := by
    simpa [piece] using (Tableau.FlowWord.last piece)
  obtain ⟨aug, proj, e, initial, first, final, stop⟩ :=
    word.prelim_execution_with_entries before (Set.mem_univ _) (.single jump)
      (by norm_num [zeroSignal])
  refine ⟨aug, proj, e, initial, first, ?_, ?_⟩
  · rw [e.signal_at_zero, first]
    rfl
  · intro t
    have bounds : t.val ∈ Set.Ico (e.boundary 0) (e.boundary ⟨e.count, by omega⟩) := by
      constructor
      · have zero : e.boundary 0 = 0 := e.first_zero
        rw [zero]
        exact t.property.1
      · rw [stop]
        have horizon := proj.1
        change aug.horizon = 1 at horizon
        exact t.property.2.trans_eq horizon
    obtain ⟨i, lo, hi⟩ := IntervalPartition.exists_boundary_piece e.boundary bounds
    rw [e.signal_eq i t ⟨lo, hi⟩]
    exact congrFun (((e.continuousStep i).2.2.2 _).1) T.bit

run_elab do
  for name in #[``packed_initial_bit,
      ``STLTableau.HybridAutomaton.PrelimExecution.signal_at_zero] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"
end Packing
end InitialJumpSynchronizationChecks
