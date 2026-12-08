import STLTableaux.Semantics.Partitions.SingletonMarkerAssignment

open STLTableau STLTableau.IntervalPartition

namespace SingletonMarkerRegression

def times : Fin 4 → ℝ := ![0, 1, 1, 2]

theorem computed_markers : singletonMarkers times = ![●, ●, ○, ●] := by
  funext i
  fin_cases i <;> simp [singletonMarkers, times]

theorem isolated : IsolatedSingletons times := by
  intro i hi he
  fin_cases i <;> norm_num [times] at *

theorem markers_compatible : SingletonCompatible times (singletonMarkers times) :=
  singletonMarkers_compatible times isolated

end SingletonMarkerRegression

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in #[
      ``singletonMarkers_compatible,
      ``SingletonMarkerRegression.computed_markers] do
    for a in ← Lean.collectAxioms n do
      unless allowed.contains a do throwError "{n} uses unexpected axiom {a}"
