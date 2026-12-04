import STLTableauxTest.Regression.PrelimPartitionConnectionChecks
import STLTableauxArchive.Automata.Recognition.PrelimBoundedPartition

/-! Two system flows with a jump that resets the physical value from 1 to 2.
In the refinement `[0,1), {1}, (1,2)`, the singleton uses the post-jump
value and the first flow ends at the pre-jump value. -/
namespace PrelimPartitionConnectionChecks
open STLTableau STLTableau.HybridAutomaton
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
