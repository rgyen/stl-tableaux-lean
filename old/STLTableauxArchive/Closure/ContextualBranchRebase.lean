import STLTableauxArchive.Closure.Catalogue.FaithfulContextualCatalogue

namespace STLTableau.Section3.ConcreteContextual
variable {Clock Var : Type*}

theorem branch_rebase [DecidableEq Clock]
    {p : Predicate Clock Var} {Λ : ClockResetSet Clock} {B Ψ : TransitionForm Clock Var}
    (hb : catalogue.Branch p Λ B) (hs : SyntacticallySubsumed B Ψ) :
    ∃ C, catalogue.Branch p Ψ.current.resets C ∧ SyntacticallySubsumed C Ψ := by
  obtain ⟨R, A, hR, ha, rfl⟩ := hb
  exact ⟨A.underReset Ψ.current.resets, ⟨R, A, hR, ha, rfl⟩,
    FaithfulClosure.underReset_target_subsumed A Ψ Λ hs⟩

end STLTableau.Section3.ConcreteContextual
