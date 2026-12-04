import STLTableaux.Syntax.FaithfulNormalizedSyntax
import STLTableauxArchive.Closure.Catalogue.FaithfulContextualCatalogue

namespace STLTableau.Section3
variable {Clock Var : Type*}

@[simp] theorem StateForm.ready_alphaReset (e : Equiv.Perm Clock) (S : StateForm Clock Var) :
    (S.alphaReset e).Ready ↔ S.Ready := by
  simp [StateForm.Ready,StateForm.alphaReset,StateForm.rename]
@[simp] theorem TransitionForm.ready_alphaOuter (e : Equiv.Perm Clock) (F : TransitionForm Clock Var) :
    (F.alphaOuter e).Ready ↔ F.Ready := by
  cases hn : F.nextPart <;>
    simp [TransitionForm.Ready,TransitionForm.alphaOuter,hn,StateForm.Ready,
      StateForm.alphaReset,StateForm.rename]
@[simp] theorem TransitionForm.ready_alphaNext (e : Equiv.Perm Clock) (F : TransitionForm Clock Var) :
    (F.alphaNext e).Ready ↔ F.Ready := by
  cases hn : F.nextPart <;>
    simp [TransitionForm.Ready,TransitionForm.alphaNext,hn]
theorem TransitionForm.AlphaEquivalent.ready {F G : TransitionForm Clock Var}
    (ha : F.AlphaEquivalent G) : F.Ready ↔ G.Ready := by
  induction ha with
  | refl => rfl
  | outer F e hf => exact F.ready_alphaOuter e
  | next F e hf => exact F.ready_alphaNext e
  | symm h ih => exact ih.symm
  | trans h g ih ig => exact ih.trans ig

namespace ConcreteContextual

theorem branch_ready [DecidableEq Clock]
    {p : Predicate Clock Var} {Λ : ClockResetSet Clock} {B : TransitionForm Clock Var}
    (hB : catalogue.Branch p Λ B) (hp : p.Ready) : B.Ready := by
  obtain ⟨R,A,hr,ha,rfl⟩ := hB
  exact (TransitionForm.ready_underReset A Λ).2 (ha.ready.mpr (ConcreteMixed.branch_ready hr hp))

theorem closure_ready [DecidableEq Clock]
    {anchor F : TransitionForm Clock Var}
    (hc : catalogue.IsClosure anchor F) (hready : anchor.Ready) : F.Ready := by
  have ha : SyntacticallySubsumed anchor (F.restrictLocals Local.Ready Local.Ready) :=
    hc.extension.restrictLocalsTarget _ _ hready.1 (fun N M hn hm => hready.2 N hn)
  have hf : catalogue.IsClosed (F.restrictLocals Local.Ready Local.Ready) := by
    intro p hp
    have hpF : Local.predicate p ∈ F.current.locals := hp.1
    have hpr : p.Ready := hp.2
    rcases hc.closed p hpF with hnone | ⟨B,hB,hBF⟩
    · exact Or.inl hnone
    · have hreadyB := branch_ready hB hpr
      exact Or.inr ⟨B,hB,hBF.restrictLocalsTarget _ _ hreadyB.1
        (fun N M hn hm => hreadyB.2 N hn)⟩
  have he := catalogue.minimal_restriction_eq hc Local.Ready Local.Ready ha hf
  rw [he]
  exact F.restrict_ready
end ConcreteContextual

end STLTableau.Section3
