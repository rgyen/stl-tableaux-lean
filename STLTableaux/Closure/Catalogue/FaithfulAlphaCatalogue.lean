import STLTableaux.Closure.Catalogue.FaithfulFreshBranch

namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace Predicate
@[simp] theorem complexity_rename (p : Predicate Clock Var) (e : Equiv.Perm Clock) :
    (p.rename e).complexity = p.complexity := by cases p <;> rfl
end Predicate
namespace TransitionForm
private theorem current_property_renamed (S : StateForm Clock Var) (e : Equiv.Perm Clock)
    (Q : Predicate Clock Var → Prop)
    (hQ : ∀ p, Q (p.rename e) ↔ Q p) :
    (∀ p, Local.predicate p ∈ (S.rename e).locals → Q p) ↔
      (∀ p, Local.predicate p ∈ S.locals → Q p) := by
  constructor
  · intro h p hp
    apply (hQ p).1
    exact h (p.rename e) ⟨.predicate p,hp,rfl⟩
  · intro h p hp
    obtain ⟨l,hl,he⟩ := hp
    cases l with
    | terminal => cases he
    | marker m => cases he
    | predicate q =>
        have he' : q.rename e = p := Local.predicate.inj he
        subst p
        exact (hQ q).2 (h q hl)

/-- Renaming bound clocks preserves clock-invariant properties of the current part. -/
theorem AlphaEquivalent.current_property {Φ Ψ : TransitionForm Clock Var}
    (h : AlphaEquivalent Φ Ψ) (Q : Predicate Clock Var → Prop)
    (hQ : ∀ (e : Equiv.Perm Clock) p, Q (p.rename e) ↔ Q p) :
    (∀ p, Local.predicate p ∈ Φ.current.locals → Q p) ↔
      (∀ p, Local.predicate p ∈ Ψ.current.locals → Q p) := by
  induction h with
  | refl => rfl
  | outer Φ e hf => exact current_property_renamed Φ.current e Q (hQ e)
  | next => rfl
  | symm h ih => exact ih.symm
  | trans h g ih ig => exact ih.trans ig
end TransitionForm
end STLTableau.Section3
