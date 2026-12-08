import STLTableauxArchive.Closure.Catalogue.FaithfulFreshBranch
import STLTableauxArchive.Closure.Residual.FreshNormalization

/-! Capture-avoiding clock renaming for the faithful mixed transition model.
Only syntactic reset binders generate alpha equivalence. -/
namespace STLTableau.Section3
variable {Clock Var : Type*}

namespace Predicate
@[simp] theorem complexity_rename (p : Predicate Clock Var) (e : Equiv.Perm Clock) :
    (p.rename e).complexity = p.complexity := by cases p <;> rfl
end Predicate

namespace StateForm
theorem alphaReset_holds (S : StateForm Clock Var) (e : Equiv.Perm Clock)
    (hfix : ∀ c ∈ S.localClocks \ S.resets.clocks, e c = c)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    (S.alphaReset e).holds σ P α k ↔ S.holds σ P α k := by
  simp only [alphaReset, rename, holds, Set.forall_mem_image, Local.holds_rename,
    ClockResetSet.apply_rename]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro l
  apply forall_congr'
  intro hl
  apply Local.holds_congr_of_agree
  exact fun c hc => S.resets.apply_pullback_agree e S.localClocks hfix α c ⟨l,hl,hc⟩

end StateForm
namespace TransitionForm

def alphaOuter (e : Equiv.Perm Clock) (Φ : TransitionForm Clock Var) :
    TransitionForm Clock Var :=
  ⟨Φ.current.alphaReset e, Φ.nextPart.map (StateForm.rename e)⟩

theorem alphaNext_holds (Φ : TransitionForm Clock Var) (e : Equiv.Perm Clock)
    (hfix : ∀ N, Φ.nextPart = some N →
      ∀ c ∈ N.localClocks \ N.resets.clocks, e c = c)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    (Φ.alphaNext e).holds σ P α k ↔ Φ.holds σ P α k := by
  cases hn : Φ.nextPart with
  | none => simp [alphaNext, holds, hn]
  | some N => simp [alphaNext, holds, hn, N.alphaReset_holds e (hfix N hn)]

theorem alphaOuter_holds (Φ : TransitionForm Clock Var) (e : Equiv.Perm Clock)
    (hfix : ∀ c ∈ Φ.bodyFreeClocks \ Φ.current.resets.clocks, e c = c)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    (Φ.alphaOuter e).holds σ P α k ↔ Φ.holds σ P α k := by
  have hagree := Φ.current.resets.apply_pullback_agree e Φ.bodyFreeClocks hfix α
  simp only [alphaOuter, holds, StateForm.alphaReset, StateForm.rename, StateForm.holds,
    Set.forall_mem_image, Local.holds_rename, ClockResetSet.apply_rename]
  apply and_congr
  · apply and_congr Iff.rfl
    apply forall_congr'
    intro l
    apply forall_congr'
    intro hl
    exact Local.holds_congr_of_agree l σ P _ _ k
      (fun c hc => hagree c (Or.inl ⟨l,hl,hc⟩))
  · cases hn : Φ.nextPart with
    | none => rfl
    | some N =>
        simp only [Option.map_some]
        split
        · change (N.rename e).holds σ P _ _ ↔ N.holds σ P _ _
          rw [StateForm.holds_rename]
          have he : ClockResetSet.elapse ((Φ.current.resets.rename e).apply α)
              (STLTableau.Judgement.duration P ⟨k.1,‹_›⟩) ∘ e =
              ClockResetSet.elapse (Φ.current.resets.apply (α ∘ e))
                (STLTableau.Judgement.duration P ⟨k.1,‹_›⟩) := by
            funext c
            exact congrArg (fun x => x + STLTableau.Judgement.duration P ⟨k.1,‹_›⟩)
              (congrFun (Φ.current.resets.apply_rename e α) c)
          rw [he]
          apply StateForm.holds_congr_of_agree
          intro c hc
          exact congrArg (fun x => x + STLTableau.Judgement.duration P ⟨k.1,‹_›⟩)
            (hagree c (Or.inr (by simpa only [hn] using hc)))
        · rfl

inductive AlphaEquivalent : TransitionForm Clock Var → TransitionForm Clock Var → Prop
  | refl (Φ) : AlphaEquivalent Φ Φ
  | outer (Φ) (e : Equiv.Perm Clock)
      (hf : ∀ c ∈ Φ.bodyFreeClocks \ Φ.current.resets.clocks, e c = c) :
      AlphaEquivalent (Φ.alphaOuter e) Φ
  | next (Φ) (e : Equiv.Perm Clock)
      (hf : ∀ N, Φ.nextPart = some N →
        ∀ c ∈ N.localClocks \ N.resets.clocks, e c = c) :
      AlphaEquivalent (Φ.alphaNext e) Φ
  | symm {Φ Ψ} : AlphaEquivalent Φ Ψ → AlphaEquivalent Ψ Φ
  | trans {Φ Ψ Χ} : AlphaEquivalent Φ Ψ → AlphaEquivalent Ψ Χ → AlphaEquivalent Φ Χ

theorem AlphaEquivalent.holds {Φ Ψ : TransitionForm Clock Var} (h : AlphaEquivalent Φ Ψ)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) : Φ.holds σ P α k ↔ Ψ.holds σ P α k := by
  induction h with
  | refl => rfl
  | outer Φ e hf => exact Φ.alphaOuter_holds e hf σ P α k
  | next Φ e hf => exact Φ.alphaNext_holds e hf σ P α k
  | symm h ih => exact ih.symm
  | trans h g ih ig => exact ih.trans ig

end TransitionForm
end STLTableau.Section3
