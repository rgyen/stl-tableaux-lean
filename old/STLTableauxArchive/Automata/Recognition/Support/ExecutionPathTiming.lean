import STLTableaux.Automata.Translation.TableauAutomata

/-! Cumulative boundaries of a list of residence times. -/
namespace STLTableau.Section4.Tableau

/-- Entry times obtained by accumulating the extracted residence times. -/
def residenceBoundary (ds : List NNReal) (i : ℕ) : ℝ := (ds.take i).sum

theorem residenceBoundary_zero (ds : List NNReal) : residenceBoundary ds 0 = 0 := by
  simp [residenceBoundary]

theorem residenceBoundary_last (ds : List NNReal) :
    residenceBoundary ds ds.length = (ds.sum : ℝ) := by simp [residenceBoundary]

theorem residenceBoundary_step (ds : List NNReal) (i : ℕ) (hi : i < ds.length) :
    residenceBoundary ds (i + 1) - residenceBoundary ds i = (ds[i] : ℝ) := by
  simp [residenceBoundary, List.sum_take_succ ds i hi]

theorem residenceBoundary_monotone (ds : List NNReal) : Monotone (residenceBoundary ds) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < ds.length
  · have hd := residenceBoundary_step ds i hi
    have hn := (ds[i]).coe_nonneg
    linarith
  · have hle : ds.length ≤ i := by omega
    simp [residenceBoundary, List.take_of_length_le hle,
      List.take_of_length_le (show ds.length ≤ i + 1 by omega)]

end STLTableau.Section4.Tableau
