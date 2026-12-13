import STLTableaux.Finiteness.Bounds.SelectedOriginCount
import STLTableaux.Finiteness.Inventory.RootTemporalSignatures
import STLTableaux.Finiteness.Inventory.RootFormulaInventory

/-! Bounds for the root formula, summed over its timed subformulas. These sums
do not depend on the size of the partition. Used in the proof of Lemma 4.36. -/
namespace STLTableau.Section4.Finiteness
open Section3
open scoped BigOperators
variable {Clock Var : Type*} [DecidableEq Clock]

/-- The selected input uses at most one origin per unit of interval resolution. -/
noncomputable def temporalOriginCap := intervalResolution

noncomputable def rootOriginBudget (root : Formula Var) : ℕ :=
  ∑ s ∈ Finiteness.rootTemporalSignatures root, temporalOriginCap s.2.1

end STLTableau.Section4.Finiteness
