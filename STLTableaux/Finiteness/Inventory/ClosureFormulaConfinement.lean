import STLTableaux.Tableau.Stability.GeneratorStability

/-! Subformula bounds for current and successor state forms. -/
namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

def LocalFormulaBelow (root : Formula Var) : Local Clock Var → Prop
  | .predicate p => p.formula ≼ root
  | _ => True

def StateFormulasBelow (root : Formula Var) (S : Section3.StateForm Clock Var) : Prop :=
  ∀ l ∈ S.locals, LocalFormulaBelow root l

def FormFormulasBelow (root : Formula Var) (F : Section3.TransitionForm Clock Var) : Prop :=
  StateFormulasBelow root F.current ∧
    ∀ N, F.nextPart = some N → StateFormulasBelow root N

theorem plain_formulas_below (root : Formula Var) :
    StateFormulasBelow root (Section3.StateForm.ofLocal (.predicate (.plain root)) :
      Section3.StateForm Clock Var) := by
  intro l hl
  have he : l = .predicate (.plain root) := hl
  subst l
  exact Formula.IsSubformula.refl root

end STLTableau.Section4.Finiteness
