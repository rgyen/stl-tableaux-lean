import STLTableauxArchive.Finiteness.Derivation.DerivationRelation
import STLTableauxArchive.ModelChecking.Preprocessing.ResolutionNormalizedInput
import STLTableaux.ModelChecking.Preprocessing.NormalizedInputPreservation

namespace STLTableau.Section3
variable {Clock Var : Type*}

@[simp] theorem Predicate.normalizedReady_rename (e : Equiv.Perm Clock) (p : Predicate Clock Var) :
    (p.rename e).NormalizedReady ↔ p.NormalizedReady := by
  cases p <;> rfl
@[simp] theorem Local.normalizedReady_rename (e : Equiv.Perm Clock) (l : Local Clock Var) :
    (l.rename e).NormalizedReady ↔ l.NormalizedReady := by
  cases l <;> simp [Local.NormalizedReady,Local.rename]
@[simp] theorem StateForm.normalizedReady_rename (e : Equiv.Perm Clock) (S : StateForm Clock Var) :
    (S.rename e).NormalizedReady ↔ S.NormalizedReady := by
  simp [StateForm.NormalizedReady,StateForm.rename]
@[simp] theorem StateForm.normalizedReady_alphaReset
    (e : Equiv.Perm Clock) (S : StateForm Clock Var) :
    (S.alphaReset e).NormalizedReady ↔ S.NormalizedReady := by
  simp [StateForm.NormalizedReady,StateForm.alphaReset,StateForm.rename]
@[simp] theorem TransitionForm.normalizedReady_alphaOuter
    (e : Equiv.Perm Clock) (F : TransitionForm Clock Var) :
    (F.alphaOuter e).NormalizedReady ↔ F.NormalizedReady := by
  cases hn : F.nextPart <;>
    simp [TransitionForm.NormalizedReady,TransitionForm.alphaOuter,hn,StateForm.NormalizedReady,
      StateForm.alphaReset,StateForm.rename]
@[simp] theorem TransitionForm.normalizedReady_alphaNext
    (e : Equiv.Perm Clock) (F : TransitionForm Clock Var) :
    (F.alphaNext e).NormalizedReady ↔ F.NormalizedReady := by
  cases hn : F.nextPart <;>
    simp [TransitionForm.NormalizedReady,TransitionForm.alphaNext,hn]
theorem TransitionForm.AlphaEquivalent.normalizedReady {F G : TransitionForm Clock Var}
    (ha : F.AlphaEquivalent G) : F.NormalizedReady ↔ G.NormalizedReady := by
  induction ha with
  | refl => rfl
  | outer F e hf => exact F.normalizedReady_alphaOuter e
  | next F e hf => exact F.normalizedReady_alphaNext e
  | symm h ih => exact ih.symm
  | trans h g ih ig => exact ih.trans ig


namespace ConcreteContextual

theorem branch_normalizedReady [DecidableEq Clock]
    {p : Predicate Clock Var} {Λ : ClockResetSet Clock} {B : TransitionForm Clock Var}
    (hB : catalogue.Branch p Λ B) (hp : p.NormalizedReady) : B.NormalizedReady := by
  obtain ⟨R,A,hr,ha,rfl⟩ := hB
  exact (TransitionForm.normalizedReady_underReset A Λ).2
    (ha.normalizedReady.mpr (ConcreteMixed.branch_normalizedReady hr hp))
end ConcreteContextual

namespace ConcreteContextual

theorem closure_normalizedReady [DecidableEq Clock]
    {anchor F : TransitionForm Clock Var}
    (hc : catalogue.IsClosure anchor F)
    (hnormalizedReady : anchor.NormalizedReady) : F.NormalizedReady := by
  have ha : SyntacticallySubsumed anchor
      (F.restrictLocals Local.NormalizedReady Local.NormalizedReady) :=
    hc.extension.restrictLocalsTarget _ _ hnormalizedReady.1
      (fun N M hn hm => hnormalizedReady.2 N hn)
  have hf : catalogue.IsClosed (F.restrictLocals Local.NormalizedReady Local.NormalizedReady) := by
    intro p hp
    have hpF : Local.predicate p ∈ F.current.locals := hp.1
    have hpr : p.NormalizedReady := hp.2
    rcases hc.closed p hpF with hnone | ⟨B,hB,hBF⟩
    · exact Or.inl hnone
    · have hnormalizedReadyB := branch_normalizedReady hB hpr
      exact Or.inr ⟨B,hB,hBF.restrictLocalsTarget _ _ hnormalizedReadyB.1
        (fun N M hn hm => hnormalizedReadyB.2 N hn)⟩
  have he := catalogue.minimal_restriction_eq hc Local.NormalizedReady Local.NormalizedReady ha hf
  rw [he]
  exact F.restrict_normalizedReady
end ConcreteContextual
end STLTableau.Section3

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock]

theorem derives_normalizedReady
    {N : Section3.StateForm Clock Var} {F : Section3.TransitionForm Clock Var}
    (hd : Derives N F) (hn : N.NormalizedReady) : F.NormalizedReady := by
  cases hd with
  | original hc _ =>
    exact ConcreteContextual.closure_normalizedReady hc
      ((Section3.TransitionForm.normalizedReady_ofState N).mpr hn)
  | resolved hd hi hf _ =>
    exact hf.normalizedReady.mpr (hd.normalizedReady
      (hi.normalizedReady.mp ((Section3.TransitionForm.normalizedReady_ofState N).mpr hn))).1

end STLTableau.Section4.Finiteness
