/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Semantics.ResidualJudgementEquivalences
import STLTableauxArchive.Closure.Residual.FreshNormalization

/-! Satisfaction under alpha-conversion of residual state and transition forms. -/
namespace STLTableau
open scoped STL

namespace StateForm
variable {Clock Var : Type*}

theorem alphaReset_satisfies (e : Equiv.Perm Clock) (S : StateForm Clock Var)
    (hfix : ∀ c ∈ S.localClocks \ S.resets.clocks, e c = c)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P) :
    (S.alphaReset e).Satisfies σ P α k ↔ S.Satisfies σ P α k := by
  simp only [alphaReset, rename, Satisfies, Set.forall_mem_image,
    Judgement.satisfies_rename, ClockResetSet.apply_rename]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro Ψ
  apply forall_congr'
  intro hΨ
  exact Judgement.satisfies_congr_of_agree
    (fun c hc => S.resets.apply_pullback_agree e S.localClocks hfix α c
      (Set.mem_iUnion.2 ⟨Ψ, Set.mem_iUnion.2 ⟨hΨ, hc⟩⟩)) σ P k

end StateForm

namespace TransitionForm
variable {Clock Var : Type*}

def Equivalent (Φ Ψ : TransitionForm Clock Var) : Prop :=
  ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P),
    Φ.Satisfies σ P α k ↔ Ψ.Satisfies σ P α k

theorem alphaOuter_equivalent (e : Equiv.Perm Clock) (Φ : TransitionForm Clock Var)
    (hfix : ∀ c ∈ Φ.bodyFreeClocks, e c = c) : (Φ.alphaOuter e).Equivalent Φ := by
  intro σ P α k
  have hagree := Φ.current.resets.apply_pullback_agree e
    ((⋃ Ψ ∈ Φ.current.locals, Ψ.freeClocks) ∪
      match Φ.nextPart with | none => ∅ | some N => N.freeClocks) hfix α
  simp only [alphaOuter, Satisfies, StateForm.alphaReset, StateForm.rename,
    Set.forall_mem_image, Judgement.satisfies_rename, ClockResetSet.apply_rename]
  apply and_congr Iff.rfl
  apply and_congr
  · apply forall_congr'
    intro Ψ
    apply forall_congr'
    intro hΨ
    exact Judgement.satisfies_congr_of_agree
      (fun c hc => hagree c (Or.inl (Set.mem_iUnion.2 ⟨Ψ, Set.mem_iUnion.2 ⟨hΨ, hc⟩⟩))) σ P k
  · cases hN : Φ.nextPart with
    | none => rfl
    | some N =>
        simp only [Option.map_some]
        split
        · rw [StateForm.satisfies_rename]
          have hcomp : ClockResetSet.elapse ((Φ.current.resets.rename e).apply α)
              (Judgement.duration P ⟨k.1, ‹_›⟩) ∘ e =
              ClockResetSet.elapse (Φ.current.resets.apply (α ∘ e))
                (Judgement.duration P ⟨k.1, ‹_›⟩) := by
            funext c
            have he := congrFun (Φ.current.resets.apply_rename e α) c
            exact congrArg (fun x => x + Judgement.duration P ⟨k.1, ‹_›⟩) he
          rw [hcomp]
          apply StateForm.satisfies_congr_of_agree N ?_ σ P _
          intro c hc
          have he := hagree c (Or.inr (by simpa [hN] using hc))
          exact congrArg (fun x => x + Judgement.duration P ⟨k.1, ‹_›⟩) he
        · rfl

theorem alphaNext_equivalent (e : Equiv.Perm Clock) (Φ : TransitionForm Clock Var)
    (hfix : ∀ N, Φ.nextPart = some N →
      ∀ c ∈ N.localClocks \ N.resets.clocks, e c = c) :
    (Φ.alphaNext e).Equivalent Φ := by
  intro σ P α k
  cases hn : Φ.nextPart with
  | none => simp [alphaNext, Satisfies, hn]
  | some N =>
      simp [alphaNext, Satisfies, hn, N.alphaReset_satisfies e (hfix N hn)]

theorem AlphaEquivalent.equivalent {Φ Ψ : TransitionForm Clock Var}
    (h : Φ.AlphaEquivalent Ψ) : Φ.Equivalent Ψ := by
  induction h with
  | refl => exact fun _ _ _ _ => Iff.rfl
  | outer Φ e hf => exact Φ.alphaOuter_equivalent e hf
  | next Φ e hf => exact Φ.alphaNext_equivalent e hf
  | symm h ih => exact fun σ P α k => (ih σ P α k).symm
  | trans h₁ h₂ ih₁ ih₂ => exact fun σ P α k => (ih₁ σ P α k).trans (ih₂ σ P α k)

end TransitionForm
end STLTableau
