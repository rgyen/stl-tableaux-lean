import STLTableaux.Closure.Normalization.FaithfulAlphaNormalization
import STLTableaux.Closure.Normalization.NormalizedStability

/-! Renaming clocks preserves the underlying STL formulas of a state form. -/
namespace STLTableau.Section3
variable {Clock Var : Type*}

@[simp] theorem StateForm.underlyingFormulas_rename (S : StateForm Clock Var)
    (e : Equiv.Perm Clock) : (S.rename e).underlyingFormulas = S.underlyingFormulas := by
  ext φ
  constructor
  · rintro ⟨p, ⟨l, hl, he⟩, rfl⟩
    cases l with
    | terminal => cases he
    | marker m => cases he
    | predicate q =>
        have hq : q.rename e = p := Local.predicate.inj he
        subst p
        exact ⟨q, hl, Predicate.formula_rename e q⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.rename e, ⟨.predicate p, hp, rfl⟩, (Predicate.formula_rename e p).symm⟩

end STLTableau.Section3
