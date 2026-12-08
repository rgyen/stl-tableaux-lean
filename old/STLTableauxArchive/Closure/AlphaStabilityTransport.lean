/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Closure.Normalization.FaithfulAlphaNormalization
import STLTableaux.Closure.Normalization.FaithfulAlphaStability

namespace STLTableau.Section3
variable {Clock Var : Type*}

theorem TransitionForm.UnderlyingStable.union {F G : TransitionForm Clock Var}
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    (hF : F.UnderlyingStable σ P) (hG : G.UnderlyingStable σ P) :
    (F.union G).UnderlyingStable σ P := by
  intro φ hφ
  rw [TransitionForm.underlyingFormulas_union] at hφ
  exact hφ.elim (hF φ) (hG φ)

@[simp] theorem StateForm.underlyingFormulas_alphaReset (S : StateForm Clock Var)
    (e : Equiv.Perm Clock) : (S.alphaReset e).underlyingFormulas = S.underlyingFormulas := by
  exact S.underlyingFormulas_rename e

@[simp] theorem TransitionForm.underlyingFormulas_alphaOuter (F : TransitionForm Clock Var)
    (e : Equiv.Perm Clock) : (F.alphaOuter e).underlyingFormulas = F.underlyingFormulas := by
  cases hN : F.nextPart <;>
    simp [underlyingFormulas, alphaOuter, hN]

@[simp] theorem TransitionForm.underlyingFormulas_alphaNext (F : TransitionForm Clock Var)
    (e : Equiv.Perm Clock) : (F.alphaNext e).underlyingFormulas = F.underlyingFormulas := by
  cases hN : F.nextPart <;>
    simp [underlyingFormulas, alphaNext, hN]

theorem TransitionForm.AlphaEquivalent.underlyingFormulas
    {F G : TransitionForm Clock Var} (h : AlphaEquivalent F G) :
    F.underlyingFormulas = G.underlyingFormulas := by
  induction h with
  | refl => rfl
  | outer F e hf => exact F.underlyingFormulas_alphaOuter e
  | next F e hf => exact F.underlyingFormulas_alphaNext e
  | symm h ih => exact ih.symm
  | trans h g ih ig => exact ih.trans ig

theorem TransitionForm.AlphaEquivalent.underlyingStable
    {F G : TransitionForm Clock Var} (h : AlphaEquivalent F G)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) :
    F.UnderlyingStable σ P ↔ G.UnderlyingStable σ P := by
  unfold UnderlyingStable
  rw [h.underlyingFormulas]

end STLTableau.Section3
