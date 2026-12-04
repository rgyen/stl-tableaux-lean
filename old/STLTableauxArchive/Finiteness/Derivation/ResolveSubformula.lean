import STLTableauxArchive.Finiteness.Inventory.ContextualClosureFormulaConfinement
import STLTableaux.Finiteness.Derivation.ResolveSubformula
import STLTableauxArchive.Finiteness.Derivation.DerivationRelation

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}
open scoped STL
variable [DecidableEq Clock]

/-- Every actual Derives output remains in the subformula envelope of its
actual input, both in the complete current labels and in the next state. -/
theorem Derives.formulas_below {N : Section3.StateForm Clock Var} {F : Section3.TransitionForm Clock Var}
    (D : Derives N F) (φ : Formula Var) (hN : Finiteness.StateFormulasBelow φ N) :
    Finiteness.FormFormulasBelow φ F := by
  cases D with
  | original hc hr => exact Finiteness.closure_formulas_below φ hc hN
  | resolved D hJ hH _ => exact D.normalized_formulas_below hJ hH φ hN

theorem Derives.current_formula_below {N : Section3.StateForm Clock Var} {F : Section3.TransitionForm Clock Var}
    (D : Derives N F) (φ : Formula Var) (hN : Finiteness.StateFormulasBelow φ N)
    (p : Predicate Clock Var) (hp : Local.predicate p ∈ F.current.locals) : p.formula ≼ φ :=
  (D.formulas_below φ hN).1 (.predicate p) hp

end STLTableau.Section4.Finiteness
