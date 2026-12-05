/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Syntax.Time.Interval

/-! Minkowski subtraction specialized to a pair of marked intervals. -/

namespace STLTableau.MarkedInterval
open scoped STL

/-- Membership in a translated interval can be pulled back by subtraction. -/
theorem mem_translate_iff {t x : ℝ} {I : MarkedInterval} :
    x ∈ translate t I ↔ x - t ∈ I := by
  simp only [mem_iff, translate]
  constructor
  · rintro ⟨hl, hr⟩
    constructor
    · rcases hl with h | ⟨h, hb⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, hb⟩
    · rcases hr with h | ⟨h, hb⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, hb⟩
  · rintro ⟨hl, hr⟩
    constructor
    · rcases hl with h | ⟨h, hb⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, hb⟩
    · rcases hr with h | ⟨h, hb⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, hb⟩

/-- Minkowski difference `K - I` (Section 2). -/
def minkowskiDifference (K I : MarkedInterval) : Set ℝ :=
  {t | ∃ k ∈ K, ∃ i ∈ I, t = k - i}

/-- Lemma A.1 (Minkowski difference). The witness is at or after `t`
because `I` lies in the nonnegative reals. -/
theorem mem_minkowskiDifference_iff {t : ℝ} {K I : MarkedInterval}
    (hI : ∀ i ∈ I, 0 ≤ i) :
    t ∈ minkowskiDifference K I ↔
      ∃ t' ≥ t, t' ∈ K ∧ t' ∈ translate t I := by
  constructor
  · rintro ⟨k, hk, i, hi, rfl⟩
    refine ⟨k, ?_, hk, ?_⟩
    · have := hI i hi
      linarith
    · rw [mem_translate_iff]
      convert hi using 1
      ring
  · rintro ⟨t', htt', ht'K, ht'I⟩
    refine ⟨t', ht'K, t' - t, ?_, ?_⟩
    · exact mem_translate_iff.mp ht'I
    · ring

end STLTableau.MarkedInterval
