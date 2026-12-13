/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Syntax.Judgements

/-! Merge laws for residual predicate and judgement satisfaction. -/

namespace STLTableau.IntervalPredicate
open scoped STL
variable {Clock Var : Type*}

/-- Eventuality case of Lemma 3.12 at the interval-predicate level. -/
theorem satisfies_eventually_merge_iff
    (σ : FiniteSignal Var) (J : MarkedInterval) (α : ClockValuation Clock)
    (c₁ d₁ c₂ : Clock) (b₁ q₁ b₂ : Marker)
    (I : BoundedTimeInterval) (φ : Formula Var) (hne : J.carrier.Nonempty)
    (hleft : (α c₂ : ℝ) < α c₁ ∨
      ((α c₂ : ℝ) = α c₁ ∧ (b₂.Includes → b₁.Includes)))
    (hjoin : (α d₁ : ℝ) < α c₂ ∨
      ((α d₁ : ℝ) = α c₂ ∧ (q₁.Includes ∨ b₂.Includes))) :
    (((σ,J,α)⊨ᵢ(↑↓[c₁,d₁,b₁,q₁]◇[I]φ)) ∧
      ((σ,J,α)⊨ᵢ(↑[c₂,b₂]◇[I]φ))) ↔
      ((σ,J,α)⊨ᵢ(↑[c₁,b₁]◇[I]φ)) := by
  have hu := carrier_union_bounded_upper J α c₁ d₁ c₂ b₁ q₁ b₂ hne hleft hjoin
  constructor
  · rintro ⟨hb, hupp⟩ t ht
    change t ∈ (⟨b₁, J.left - α c₁, J.right, J.rightBoundary⟩ : Scope).carrier at ht
    rw [← hu] at ht
    exact ht.elim (hb t) (hupp t)
  · intro h
    constructor
    · intro t ht
      apply h t
      change t ∈ (⟨b₁, J.left - α c₁, J.right, J.rightBoundary⟩ : Scope).carrier
      rw [← hu]
      exact Or.inl ht
    · intro t ht
      apply h t
      change t ∈ (⟨b₁, J.left - α c₁, J.right, J.rightBoundary⟩ : Scope).carrier
      rw [← hu]
      exact Or.inr ht

/-- Always case of Lemma 3.12 at the interval-predicate level. -/
theorem satisfies_always_merge_iff
    (σ : FiniteSignal Var) (J : MarkedInterval) (α : ClockValuation Clock)
    (c₁ d₁ c₂ : Clock) (b₁ q₁ b₂ : Marker)
    (I : BoundedTimeInterval) (φ : Formula Var) (hne : J.carrier.Nonempty)
    (hleft : (α c₂ : ℝ) < α c₁ ∨
      ((α c₂ : ℝ) = α c₁ ∧ (b₂.Includes → b₁.Includes)))
    (hjoin : (α d₁ : ℝ) < α c₂ ∨
      ((α d₁ : ℝ) = α c₂ ∧ (q₁.Includes ∨ b₂.Includes))) :
    (((σ,J,α)⊨ᵢ(↑↓[c₁,d₁,b₁,q₁]□[I]φ)) ∧
      ((σ,J,α)⊨ᵢ(↑[c₂,b₂]□[I]φ))) ↔
      ((σ,J,α)⊨ᵢ(↑[c₁,b₁]□[I]φ)) := by
  have hu := carrier_union_bounded_upper_alwaysRegion J α c₁ d₁ c₂ b₁ q₁ b₂ I
    hne hleft hjoin
  constructor
  · rintro ⟨hb, hupp⟩ t ht hs
    change t.1 ∈ (alwaysRegion ⟨b₁, J.left - α c₁, J.right, J.rightBoundary⟩ I).carrier at ht
    rw [← hu] at ht
    exact ht.elim (fun ht => hb t ht hs) (fun ht => hupp t ht hs)
  · intro h
    constructor
    · intro t ht hs
      apply h t _ hs
      change t.1 ∈ (alwaysRegion ⟨b₁, J.left - α c₁, J.right, J.rightBoundary⟩ I).carrier
      rw [← hu]
      exact Or.inl ht
    · intro t ht hs
      apply h t _ hs
      change t.1 ∈ (alwaysRegion ⟨b₁, J.left - α c₁, J.right, J.rightBoundary⟩ I).carrier
      rw [← hu]
      exact Or.inr ht

end STLTableau.IntervalPredicate

namespace STLTableau.Judgement
open scoped STL
variable {Clock Var : Type*}

/-- Judgement-level eventually case of Lemma 3.12, including terminal positions. -/
theorem satisfies_eventually_merge_iff
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Position P)
    (c₁ d₁ c₂ : Clock) (b₁ q₁ b₂ : Marker)
    (I : BoundedTimeInterval) (φ : Formula Var)
    (hleft : (α c₂ : ℝ) < α c₁ ∨
      ((α c₂ : ℝ) = α c₁ ∧ (b₂.Includes → b₁.Includes)))
    (hjoin : (α d₁ : ℝ) < α c₂ ∨
      ((α d₁ : ℝ) = α c₂ ∧ (q₁.Includes ∨ b₂.Includes))) :
    ((σ,P,α,k)⊨ⱼ
      ((↑↓[c₁,d₁,b₁,q₁]◇[I]φ : IntervalPredicate Clock Var) ∧ⱼ
        (↑[c₂,b₂]◇[I]φ : IntervalPredicate Clock Var))) ↔
      ((σ,P,α,k)⊨ⱼ((↑[c₁,b₁]◇[I]φ : IntervalPredicate Clock Var) :
        Judgement Clock Var)) := by
  by_cases hk : k.1 < P.size
  · simp only [Satisfies, dif_pos hk]
    exact IntervalPredicate.satisfies_eventually_merge_iff
      σ (P.interval ⟨k.1, hk⟩) α c₁ d₁ c₂ b₁ q₁ b₂ I φ
      (P.nonempty _) hleft hjoin
  · simp [Satisfies, hk]

/-- Judgement-level always case of Lemma 3.12, including terminal positions. -/
theorem satisfies_always_merge_iff
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Position P)
    (c₁ d₁ c₂ : Clock) (b₁ q₁ b₂ : Marker)
    (I : BoundedTimeInterval) (φ : Formula Var)
    (hleft : (α c₂ : ℝ) < α c₁ ∨
      ((α c₂ : ℝ) = α c₁ ∧ (b₂.Includes → b₁.Includes)))
    (hjoin : (α d₁ : ℝ) < α c₂ ∨
      ((α d₁ : ℝ) = α c₂ ∧ (q₁.Includes ∨ b₂.Includes))) :
    ((σ,P,α,k)⊨ⱼ
      ((↑↓[c₁,d₁,b₁,q₁]□[I]φ : IntervalPredicate Clock Var) ∧ⱼ
        (↑[c₂,b₂]□[I]φ : IntervalPredicate Clock Var))) ↔
      ((σ,P,α,k)⊨ⱼ((↑[c₁,b₁]□[I]φ : IntervalPredicate Clock Var) :
        Judgement Clock Var)) := by
  by_cases hk : k.1 < P.size
  · simp only [Satisfies, dif_pos hk]
    exact IntervalPredicate.satisfies_always_merge_iff
      σ (P.interval ⟨k.1, hk⟩) α c₁ d₁ c₂ b₁ q₁ b₂ I φ
      (P.nonempty _) hleft hjoin
  · simp [Satisfies, hk]

end STLTableau.Judgement
