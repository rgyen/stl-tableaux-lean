import STLTableaux.Finiteness.Bounds.SelectedResolutionBudget
import STLTableauxArchive.Finiteness.Bounds.SelectedRootCount

namespace STLTableau.Section4.Finiteness
variable {Var : Type*}

theorem root_step_budget_le_eleven_inventory_resolution (root : Formula Var) :
    rootStepBudget root≤11*(Finiteness.rootPlainFormulas root).card*Finiteness.formulaResolution root := by
  have hb := root_origin_budget_le_nine_inventory_resolution root
  have hp := Finiteness.formula_resolution_pos root
  have hn := Nat.mul_le_mul_left (2*(Finiteness.rootPlainFormulas root).card) hp
  unfold rootStepBudget
  nlinarith

theorem root_step_budget_le_eleven_size_resolution (root : Formula Var) :
    rootStepBudget root≤11*literalFormulaSize root*Finiteness.formulaResolution root :=
  (root_step_budget_le_eleven_inventory_resolution root).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 11 (root_inventory_card_le_literal_size root)))

end STLTableau.Section4.Finiteness
