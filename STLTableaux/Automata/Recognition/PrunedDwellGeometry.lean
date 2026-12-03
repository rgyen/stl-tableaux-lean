import Mathlib.Tactic

/-! Monotonicity of boundaries determined by nonnegative dwell durations. -/
namespace STLTableau.Section4.Tableau
/-- Durations alone give monotone absolute boundaries, including zero dwells. -/
theorem dwell_boundaries_monotone {n : ℕ} (b : Fin (n + 1) → ℝ) (d : ℕ → NNReal)
    (hduration : ∀ i : Fin n, (d i.val : ℝ) =
      b ⟨i.val + 1, by omega⟩ - b ⟨i.val, by omega⟩) : Monotone b := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  have hd := hduration i
  have hn := (d i.val).property
  change b ⟨i.val, by omega⟩ ≤ b ⟨i.val + 1, by omega⟩
  linarith

end STLTableau.Section4.Tableau
