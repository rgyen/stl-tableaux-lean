/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Semantics.Partitions.SingletonBoundaryPartition

namespace STLTableau.IntervalPartition

/-- The initial assignment uses a singleton for zero duration and a
left-closed, right-open interval for positive duration. -/
def rawBoundaryPiece {n : ℕ} (b : Fin (n + 1) → ℝ) (i : Fin n) : Set ℝ :=
  if b ⟨i.val, by omega⟩ = b ⟨i.val + 1, by omega⟩ then
    {b ⟨i.val, by omega⟩}
  else Set.Ico (b ⟨i.val, by omega⟩) (b ⟨i.val + 1, by omega⟩)

/-- Opening a positive piece after a singleton only removes its left point;
the singleton keeps that point. No endpoint is added to a raw piece. -/
theorem markedBoundaryPiece_subset_raw {n : ℕ}
    (b : Fin (n + 1) → ℝ) (m : Fin (n + 1) → Marker) (i : Fin n)
    (hright : b ⟨i.val, by omega⟩ ≠ b ⟨i.val + 1, by omega⟩ →
      m ⟨i.val + 1, by omega⟩ = ●) :
    (markedBoundaryPiece b m i).carrier ⊆ rawBoundaryPiece b i := by
  intro x hx
  have hc := markedBoundaryPiece_subset_closed b m i hx
  unfold rawBoundaryPiece
  split_ifs with he
  · exact Set.mem_singleton_iff.mpr (le_antisymm (he ▸ hc.2) hc.1)
  · refine ⟨hc.1, ?_⟩
    have hr := (MarkedInterval.mem_iff.mp hx).2
    simpa [markedBoundaryPiece, hright he, Marker.complement, Marker.Includes] using hr

/-- Pointwise atomic obligations transfer by restriction, exactly as in the
label argument. This does not assert satisfaction of a whole trace. -/
theorem markedBoundaryPiece_preserves_predicate {n : ℕ}
    (b : Fin (n + 1) → ℝ) (m : Fin (n + 1) → Marker) (i : Fin n)
    (hright : b ⟨i.val, by omega⟩ ≠ b ⟨i.val + 1, by omega⟩ →
      m ⟨i.val + 1, by omega⟩ = ●)
    (P : ℝ → Prop) (hP : ∀ t ∈ rawBoundaryPiece b i, P t) :
    ∀ t ∈ (markedBoundaryPiece b m i).carrier, P t :=
  fun t ht => hP t (markedBoundaryPiece_subset_raw b m i hright ht)

end STLTableau.IntervalPartition
