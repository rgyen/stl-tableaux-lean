/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Semantics.ResidualJudgementEquivalences
import STLTableauxArchive.Closure.Residual.AlphaConversion

/-! Alpha-conversion within a one-hole judgement context. -/
namespace STLTableau
open scoped STL

namespace Judgement
variable {Clock Var : Type*}

/-- Uniform clock renaming is alpha-conversion when it fixes every free clock.
For a reset judgement, its reset-bound clocks are excluded from this condition. -/
theorem rename_equivalent (e : Equiv.Perm Clock) (Ψ : Judgement Clock Var)
    (hfix : ∀ c ∈ Ψ.freeClocks, e c = c) : Ψ.rename e ≡ⱼ Ψ := by
  intro σ P α k
  rw [satisfies_rename]
  exact satisfies_congr_of_agree (fun c hc => by simp [hfix c hc]) σ P k

/-- One-hole judgement contexts from the alpha-conversion lemma. -/
inductive Context (Clock Var : Type*) where
  | hole
  | conjLeft (context : Context Clock Var) (right : Judgement Clock Var)
  | conjRight (left : Judgement Clock Var) (context : Context Clock Var)
  | next (context : Context Clock Var)
  | reset (resets : ClockResetSet Clock) (context : Context Clock Var)

namespace Context

def fill (Ψ : Judgement Clock Var) : Context Clock Var → Judgement Clock Var
  | .hole => Ψ
  | .conjLeft K Χ => .conj (fill Ψ K) Χ
  | .conjRight Χ K => .conj Χ (fill Ψ K)
  | .next K => .next (fill Ψ K)
  | .reset Λ K => .reset Λ (fill Ψ K)

theorem fill_equivalent (K : Context Clock Var) {Ψ Χ : Judgement Clock Var}
    (h : Ψ ≡ⱼ Χ) : K.fill Ψ ≡ⱼ K.fill Χ := by
  intro σ P α k
  induction K generalizing α k with
  | hole => exact h σ P α k
  | conjLeft K Θ ih => exact and_congr (ih α k) Iff.rfl
  | conjRight Θ K ih => exact and_congr Iff.rfl (ih α k)
  | reset Λ K ih => exact ih (Λ.apply α) k
  | next K ih =>
      simp only [fill, Satisfies]
      split
      · exact ih _ _
      · rfl

/-- Alpha-conversion may be performed inside any surrounding reset/next/conjunction. -/
theorem fill_rename_equivalent (K : Context Clock Var) (e : Equiv.Perm Clock)
    (Ψ : Judgement Clock Var) (hfix : ∀ c ∈ Ψ.freeClocks, e c = c) :
    K.fill (Ψ.rename e) ≡ⱼ K.fill Ψ :=
  K.fill_equivalent (Ψ.rename_equivalent e hfix)

end Context

end Judgement
end STLTableau
