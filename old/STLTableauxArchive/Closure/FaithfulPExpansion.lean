import STLTableaux.Closure.Subsumption.FaithfulClosureOrder

/-! The globally minimal single-predicate step used to guide closure search.
It is included in the revised branchwise relation; it takes only the identity
on a source that is already rule-closed for the selected predicate.
Preservation records source-next alpha conversion explicitly. -/
namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace ClosureCatalogue

/-- The auxiliary single-predicate step. Membership of p in the current
source is supplied by the surrounding search. -/
def PExpansion (E : ClosureCatalogue Clock Var) (p : Predicate Clock Var)
    (F G : TransitionForm Clock Var) : Prop :=
  (E.RuleClosedFor F p ∧ G = F) ∨
    (¬ E.RuleClosedFor F p ∧ SyntacticallySubsumed F G ∧ E.RuleClosedFor G p ∧
      ∀ H, SyntacticallySubsumed F H → E.RuleClosedFor H p →
        SyntacticallySubsumed H G → SyntacticallySubsumed G H)

/-- Minimize a single-predicate-closed extension inside a fixed upper bound.
All six component names and reset assignments are kept literal here. -/
theorem pExpansion_exists_below (E : ClosureCatalogue Clock Var)
    {F U : TransitionForm Clock Var} (p : Predicate Clock Var)
    (hext : SyntacticallySubsumed F U) (hc : E.RuleClosedFor U p) :
    ∃ G, E.PExpansion p F G ∧ SyntacticallySubsumed G U := by
  classical
  by_cases hcF : E.RuleClosedFor F p
  · exact ⟨F, Or.inl ⟨hcF, rfl⟩, hext⟩
  let Candidate := fun G : TransitionForm Clock Var =>
    SyntacticallySubsumed F G ∧ E.RuleClosedFor G p ∧ SyntacticallySubsumed G U
  obtain ⟨G, hG⟩ := exists_minimalFor_of_wellFoundedLT Candidate
    TransitionForm.componentCount ⟨U, hext, hc, .refl U⟩
  refine ⟨G, Or.inr ⟨hcF, hG.1.1, hG.1.2.1, ?_⟩, hG.1.2.2⟩
  intro H hFH hcH hHG
  have hcount := hHG.componentCount_le
  have hmin := hG.2 ⟨hFH, hcH, hHG.trans hG.1.2.2⟩ hcount
  have heq := hHG.eq_of_componentCount_eq (Nat.le_antisymm hcount hmin)
  subst H
  exact .refl G

theorem PExpansion.extension {E : ClosureCatalogue Clock Var}
    {p : Predicate Clock Var} {F G : TransitionForm Clock Var}
    (h : E.PExpansion p F G) : SyntacticallySubsumed F G := by
  rcases h with ⟨_, rfl⟩ | ⟨_, h, _⟩
  · exact .refl _
  · exact h

theorem PExpansion.target_ruleClosed {E : ClosureCatalogue Clock Var}
    {p : Predicate Clock Var} {F G : TransitionForm Clock Var}
    (h : E.PExpansion p F G) : E.RuleClosedFor G p := by
  rcases h with ⟨h, rfl⟩ | ⟨_, _, h, _⟩ <;> exact h

theorem PExpansion.eq_of_source_ruleClosed {E : ClosureCatalogue Clock Var}
    {p : Predicate Clock Var} {F G : TransitionForm Clock Var}
    (h : E.PExpansion p F G) (hc : E.RuleClosedFor F p) : G = F := by
  rcases h with ⟨_,he⟩ | ⟨hn,_⟩
  · exact he
  · exact (hn hc).elim

end ClosureCatalogue

end STLTableau.Section3
