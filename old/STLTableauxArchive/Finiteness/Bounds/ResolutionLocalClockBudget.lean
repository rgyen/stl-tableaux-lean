import STLTableaux.Finiteness.Bounds.ResolutionClockBudget
import STLTableauxArchive.Finiteness.Bounds.RootTemporalBudgetCore

namespace STLTableau.Section4.Finiteness
variable {Var : Type*}

theorem root_clock_budget_le_signatures_resolution (root : Formula Var) :
    rootLocalClockBudget root ≤
      (rootTemporalSignatures root).card * (2 * formulaResolution root + 5) := by
  classical
  unfold rootLocalClockBudget
  calc
    _ ≤ ∑ _s ∈ rootTemporalSignatures root, (2 * formulaResolution root + 5) := by
      apply Finset.sum_le_sum
      intro s hs
      have hr := signature_resolution_le root s hs
      rcases s with ⟨kind,I,φ⟩
      cases kind <;> cases I <;> simp only [boundedTemporalCap,intervalResolution] at hr ⊢ <;> omega
    _ = _ := by simp [Nat.mul_comm]

theorem root_clock_budget_le_formula_inventory (root : Formula Var) :
    rootLocalClockBudget root ≤
      (rootPlainFormulas root).card * (2 * formulaResolution root + 5) :=
  (root_clock_budget_le_signatures_resolution root).trans
    (Nat.mul_le_mul_right _ (root_temporal_signatures_card_le_plain root))

/-- Linear resolution bound, including untimed formulas with resolution one. -/
theorem root_clock_budget_le_seven_size_resolution (root : Formula Var) :
    rootLocalClockBudget root ≤ 7 * (rootPlainFormulas root).card * formulaResolution root := by
  classical
  have hsum : rootLocalClockBudget root ≤
      (rootTemporalSignatures root).card * (7 * formulaResolution root) := by
    unfold rootLocalClockBudget
    calc
      _ ≤ ∑ _s ∈ rootTemporalSignatures root, (7 * formulaResolution root) := by
        apply Finset.sum_le_sum
        intro s hs
        have hr := signature_resolution_le root s hs
        have hpos := (interval_resolution_pos s.2.1).trans hr
        rcases s with ⟨kind,I,φ⟩
        cases kind <;> cases I <;>
          simp only [boundedTemporalCap,intervalResolution] at hr ⊢ <;> omega
      _ = _ := by simp [Nat.mul_comm]
  calc
    _ ≤ (rootTemporalSignatures root).card * (7 * formulaResolution root) := hsum
    _ ≤ (rootPlainFormulas root).card * (7 * formulaResolution root) :=
      Nat.mul_le_mul_right _ (root_temporal_signatures_card_le_plain root)
    _ = _ := by ring

end STLTableau.Section4.Finiteness
