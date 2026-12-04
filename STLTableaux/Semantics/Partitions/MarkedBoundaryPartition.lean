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

theorem markedBoundaryPiece_disjoint {n : ℕ} (b : Fin (n + 1) → ℝ)
    (hb : StrictMono b) (m : Fin (n + 1) → Marker)
    {i j : Fin n} (hij : i < j) :
    Disjoint (markedBoundaryPiece b m i).carrier (markedBoundaryPiece b m j).carrier := by
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hi := markedBoundaryPiece_subset_closed b m i hxi
  have hj := markedBoundaryPiece_subset_closed b m j hxj
  have hle : b ⟨i.val + 1, by omega⟩ ≤ b ⟨j.val, by omega⟩ :=
    hb.monotone (by change i.val + 1 ≤ j.val; exact hij)
  have he : b ⟨i.val + 1, by omega⟩ = b ⟨j.val, by omega⟩ :=
    le_antisymm hle (hj.1.trans hi.2)
  have heidx := hb.injective he
  have hx : x = b ⟨i.val + 1, by omega⟩ :=
    le_antisymm hi.2 (he ▸ hj.1)
  have hri := (MarkedInterval.mem_iff.mp hxi).2
  have hlj := (MarkedInterval.mem_iff.mp hxj).1
  change (x < b ⟨i.val + 1, by omega⟩ ∨
    (x = b ⟨i.val + 1, by omega⟩ ∧ (Marker.complement (m _)).Includes)) at hri
  change (b ⟨j.val, by omega⟩ < x ∨
    (b ⟨j.val, by omega⟩ = x ∧ (m _).Includes)) at hlj
  rw [hx, heidx] at hri
  rw [hx, he] at hlj
  cases hm : m ⟨j.val, by omega⟩ <;>
    simp [hm, Marker.complement, Marker.Includes] at hri hlj

end STLTableau.IntervalPartition
