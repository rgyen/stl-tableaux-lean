import STLTableauxArchive.Automata.Execution.BoundedZeroTimeExtension
import STLTableauxArchive.Automata.Recognition.PrelimPartitionConnection
import STLTableauxTest.Regression.PrelimPartitionConnectionChecks
import STLTableauxArchive.Automata.Recognition.PrelimBoundedPartition

/-! Two system flows with a jump that resets the physical value from 1 to 2.
In the refinement `[0,1), {1}, (1,2)`, the singleton uses the post-jump
value and the first flow ends at the pre-jump value. -/
namespace PrelimPartitionConnectionChecks
open STLTableau STLTableau.HybridAutomaton

theorem singleton_next_idle :
    e.cellExitState full R fine ⟨1, by decide⟩ =
      e.cellEntryState full R fine ⟨2, by decide⟩ :=
  e.singleton_next_idle full R fine _ _ rfl (by change (1 : ℝ) - 1 = 0; ring)

theorem actual_connector : Relation.ReflTransGen H.DiscreteStep
    (e.cellExitState full R fine ⟨0, by decide⟩)
    (e.cellEntryState full R fine ⟨1, by decide⟩) :=
  e.cell_connector full R fine _ _ rfl

theorem singleton_observes_postjump :
    (e.cellEntryState full R fine ⟨1, by decide⟩).val.2 () = 2 := by
  rw [← e.cell_entry_signal full R fine]
  change (if (1 : ℝ) < 1 then 1 else 1 + 1) = 2
  norm_num

theorem singleton_exit_is_entry :
    e.cellExitState full R fine ⟨1, by decide⟩ =
      e.cellEntryState full R fine ⟨1, by decide⟩ :=
  e.singleton_cell_state full R fine _ (by change (1 : ℝ) - 1 = 0; ring)

theorem first_exit_prejump :
    (e.cellExitState full R fine ⟨0, by decide⟩).val.2 () = 1 := by
  change (if (e.cellOwner full R fine ⟨0, by decide⟩).val = 0 then
    (R.interval ⟨0, by decide⟩).right - e.boundary (e.cellOwner full R fine ⟨0, by decide⟩).castSucc
    else 2 + ((R.interval ⟨0, by decide⟩).right -
      e.boundary (e.cellOwner full R fine ⟨0, by decide⟩).castSucc)) = 1
  rw [first_owner]
  dsimp only [R, IntervalPartition.ofSingletonBoundaries,
    IntervalPartition.markedBoundaryPiece, bs, e]
  norm_num

theorem boundary_values_differ :
    (e.cellExitState full R fine ⟨0, by decide⟩).val.2 () ≠
      (e.cellEntryState full R fine ⟨1, by decide⟩).val.2 () := by
  rw [first_exit_prejump, singleton_observes_postjump]
  norm_num

theorem refined_actual_observation (t : σ.Time)
    (u : Set.Icc (0 : ℝ) (e.refinedObservedFlow full R fine ⟨2, by decide⟩
      (by change (0 : ℝ) < 2 - 1; norm_num)).duration)
    (time : (R.interval ⟨2, by decide⟩).left + u.val = t.val)
    (before : u.val < (e.refinedObservedFlow full R fine ⟨2, by decide⟩
      (by change (0 : ℝ) < 2 - 1; norm_num)).duration) :
    (e.refinedObservedFlow full R fine ⟨2, by decide⟩
      (by change (0 : ℝ) < 2 - 1; norm_num)).curve u = σ.value t :=
  e.refinedObservedFlow_observe full R fine _ _ t u time before

run_elab do
  for name in #[``singleton_next_idle,
      ``actual_connector,
      ``singleton_observes_postjump,
      ``first_exit_prejump,
      ``boundary_values_differ,
      ``singleton_exit_is_entry,
      ``refined_actual_observation] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"

theorem bounded : ∀ (k : Fin e.count) (live : k.val + 1 < e.count),
    H.BoundedZeroTime 1 (e.finish k) (e.start ⟨k.val + 1, live⟩) := by
  intro k live
  have index : k = ⟨0, by decide⟩ := Fin.ext (by
    change k.val = 0
    change k.val + 1 < 2 at live
    omega)
  subst k
  exact H.boundedZeroTime_single (by decide) jump

theorem bounded_boundary_action : (H.boundedZeroTimeExtension 1).DiscreteStep
    (e.cellExitState full R fine ⟨0, by decide⟩)
    (e.cellEntryState full R fine ⟨1, by decide⟩) := by
  rcases e.cell_action_zeroTimeExtension full R fine 1 bounded
      ⟨0, by decide⟩ ⟨1, by decide⟩ rfl with idle | action
  · exact (boundary_values_differ (congrArg (fun s : H.State => s.val.2 ()) idle)).elim
  · exact action

theorem extended_positive_curve_unchanged :
    ((e.inZeroTimeExtension H 1).refinedObservedFlow full R fine ⟨0, by decide⟩
      (by change (0 : ℝ) < 1 - 0; norm_num)).curve =
      (e.refinedObservedFlow full R fine ⟨0, by decide⟩
        (by change (0 : ℝ) < 1 - 0; norm_num)).curve :=
  (e.refinedObservedFlow_inZeroTimeExtension full R fine 1 ⟨0, by decide⟩
    (by change (0 : ℝ) < 1 - 0; norm_num)).2.2

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in #[
      ``bounded_boundary_action,
      ``extended_positive_curve_unchanged] do
    for a in ← Lean.collectAxioms n do
      unless allowed.contains a do throwError "{n} uses unexpected axiom {a}"

end PrelimPartitionConnectionChecks
