import STLTableaux.Finiteness.Bounds.SelectedOriginCount
import STLTableaux.Finiteness.Inventory.RootTemporalSignatures
import STLTableaux.Finiteness.Inventory.RootFormulaInventory

/-! Bounds for the root formula, summed over its timed subformulas. These sums
do not depend on the size of the partition. Used in the proof of Lemma 4.36. -/
namespace STLTableau.Section4.Finiteness
open Section3
open scoped BigOperators
variable {Clock Var : Type*} [DecidableEq Clock]

noncomputable def temporalOriginCap : TimeInterval → ℕ
  | .bounded I => 2*⌊I.upper/(I.upper-I.lower)⌋₊+7
  | .unbounded _ => 1

noncomputable def rootOriginBudget (root : Formula Var) : ℕ :=
  ∑ s ∈ Finiteness.rootTemporalSignatures root, temporalOriginCap s.2.1

end STLTableau.Section4.Finiteness
