import STLTableaux.Semantics.Partitions.BoundaryPartition

/-! Marker-aware partitions on strictly increasing boundaries. At each cut,
the left marker of the next piece determines ownership of the shared point.
This construction neither adds pieces nor represents zero-time graph steps. -/
namespace STLTableau.IntervalPartition

def markedBoundaryPiece {n : ℕ} (b : Fin (n + 1) → ℝ)
    (m : Fin (n + 1) → Marker) (i : Fin n) : MarkedInterval :=
  ⟨b ⟨i.val, by omega⟩, b ⟨i.val + 1, by omega⟩,
    m ⟨i.val, by omega⟩, Marker.complement (m ⟨i.val + 1, by omega⟩)⟩

theorem markedBoundaryPiece_subset_closed {n : ℕ} (b : Fin (n + 1) → ℝ)
    (m : Fin (n + 1) → Marker) (i : Fin n) :
    (markedBoundaryPiece b m i).carrier ⊆
      Set.Icc (b ⟨i.val, by omega⟩) (b ⟨i.val + 1, by omega⟩) :=
  fun _ hx => ⟨MarkedInterval.left_le_of_mem hx, MarkedInterval.le_right_of_mem hx⟩

end STLTableau.IntervalPartition
