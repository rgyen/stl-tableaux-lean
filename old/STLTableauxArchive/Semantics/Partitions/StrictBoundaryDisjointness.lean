/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Semantics.Partitions.MarkedBoundaryPartition

namespace STLTableau.IntervalPartition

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
