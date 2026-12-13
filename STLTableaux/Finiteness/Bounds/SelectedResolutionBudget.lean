import STLTableaux.Finiteness.Bounds.SelectedRootBudget
import STLTableaux.Finiteness.Bounds.ResolutionClockBudget

/-! Bounds the number of tracked truth intervals in terms of formula resolution.
For bounded timing the count uses the ceiling of the upper endpoint divided by the width. For
unbounded timing it uses one. Used in the proof of Lemma 4.36. -/
namespace STLTableau.Section4.Finiteness
open scoped BigOperators
variable {Var : Type*}

/-- Counts constructor occurrences in the formula syntax, with truth and atoms of size one. -/
def literalFormulaSize : Formula Var → ℕ
  | .truth | .atom _ => 1
  | .neg φ => literalFormulaSize φ+1
  | .and φ ψ | .until _ φ ψ => literalFormulaSize φ+literalFormulaSize ψ+1

theorem root_inventory_card_le_literal_size (root : Formula Var) :
    (Finiteness.rootPlainFormulas root).card≤literalFormulaSize root := by
  classical
  induction root with
  | truth | atom => simp [Finiteness.rootPlainFormulas,literalFormulaSize]
  | neg φ ih =>
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)
  | and φ ψ ih ik =>
    have hc := Finset.card_union_le (Finiteness.rootPlainFormulas φ) (Finiteness.rootPlainFormulas ψ)
    have hi := Finset.card_insert_le (.and φ ψ) (Finiteness.rootPlainFormulas φ∪Finiteness.rootPlainFormulas ψ)
    change (insert (.and φ ψ) (Finiteness.rootPlainFormulas φ∪Finiteness.rootPlainFormulas ψ)).card≤literalFormulaSize φ+literalFormulaSize ψ+1
    omega
  | «until» I φ ψ ih ik =>
    have hc := Finset.card_union_le (Finiteness.rootPlainFormulas φ) (Finiteness.rootPlainFormulas ψ)
    have hi := Finset.card_insert_le (.until I φ ψ) (Finiteness.rootPlainFormulas φ∪Finiteness.rootPlainFormulas ψ)
    change (insert (.until I φ ψ) (Finiteness.rootPlainFormulas φ∪Finiteness.rootPlainFormulas ψ)).card≤literalFormulaSize φ+literalFormulaSize ψ+1
    omega

theorem root_origin_budget_le_inventory_resolution (root : Formula Var) :
    rootOriginBudget root ≤ (rootPlainFormulas root).card * formulaResolution root := by
  classical
  unfold rootOriginBudget
  calc
    _ ≤ ∑ _s ∈ rootTemporalSignatures root, formulaResolution root :=
      Finset.sum_le_sum fun s hs => signature_resolution_le root s hs
    _ = (rootTemporalSignatures root).card * formulaResolution root := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (root_temporal_signatures_card_le_plain root)

theorem root_origin_budget_le_size_resolution (root : Formula Var) :
    rootOriginBudget root ≤ literalFormulaSize root * formulaResolution root :=
  (root_origin_budget_le_inventory_resolution root).trans
    (Nat.mul_le_mul_right _ (root_inventory_card_le_literal_size root))

end STLTableau.Section4.Finiteness
