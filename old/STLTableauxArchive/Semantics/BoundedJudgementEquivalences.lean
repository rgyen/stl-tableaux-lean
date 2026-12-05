/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Rules.Finite.Equivalences

/-! Structural laws and fixed-marker equivalences on bounded judgements. -/

namespace STLTableau
open scoped STL
open STLTableau.IntervalPredicate STLTableau.Judgement
variable {Clock Var : Type*}

/-- Interval-predicate satisfaction depends only on its occurring clocks. -/
private theorem predicate_satisfies_congr {p : IntervalPredicate Clock Var}
    {α β : ClockValuation Clock} (h : ∀ c ∈ predicateClocks p, α c = β c)
    (σ : FiniteSignal Var) (J : MarkedInterval) :
    ((σ, J, α) ⊨ₚᵢ p) ↔ ((σ, J, β) ⊨ₚᵢ p) := by
  cases p with
  | plain φ => rfl
  | upper c b kind I φ =>
      have hc : α c = β c := h c (by simp [predicateClocks])
      cases kind <;> simp [predicateSatisfies, IntervalPredicate.scope, hc]
  | bounded c d b b' kind I φ =>
      have hc : α c = β c := h c (by simp [predicateClocks])
      have hd : α d = β d := h d (by simp [predicateClocks])
      cases kind <;> simp [predicateSatisfies, IntervalPredicate.scope, hc, hd]

/-- Satisfaction depends only on the free clocks of a judgement. -/
theorem satisfies_congr_of_agree {Ψ : Judgement Clock Var}
    {α β : ClockValuation Clock} (h : ∀ c ∈ freeClocks Ψ, α c = β c)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (k : Position P) :
    ((σ, P, α, k) ⊨ₚ Ψ) ↔ ((σ, P, β, k) ⊨ₚ Ψ) := by
  induction Ψ generalizing α β k with
  | terminal => rfl
  | clock c r a =>
      have hc := h c (by simp [freeClocks])
      simp [satisfies, hc]
  | leftMarker m => rfl
  | predicate p =>
      simp only [satisfies]
      split
      · exact predicate_satisfies_congr h σ _
      · rfl
  | next Ψ ih =>
      simp only [satisfies]
      split
      · apply ih
        intro c hc
        simp [ClockResetSet.elapse, h c (by simpa [freeClocks] using hc)]
      · rfl
  | reset Λ Ψ ih =>
      apply ih
      intro c hc
      cases hΛ : Λ.value c with
      | some a => simp [ClockResetSet.apply, hΛ]
      | none =>
          have hcnot : c ∉ Λ.clocks := by
            rintro ⟨a, ha⟩
            rw [hΛ] at ha
            cases ha
          have hcfree : c ∈ freeClocks (.reset Λ Ψ) := ⟨hc, hcnot⟩
          have hα : Λ.apply α c = α c := by
            unfold ClockResetSet.apply
            rw [hΛ]
          have hβ : Λ.apply β c = β c := by
            unfold ClockResetSet.apply
            rw [hΛ]
          rw [hα, hβ]
          exact h c hcfree
  | conj Φ Ψ ihΦ ihΨ =>
      constructor
      · rintro ⟨hΦ, hΨ⟩
        constructor
        · exact (ihΦ (fun c hc => h c (Or.inl hc)) k).1 hΦ
        · exact (ihΨ (fun c hc => h c (Or.inr hc)) k).1 hΨ
      · rintro ⟨hΦ, hΨ⟩
        constructor
        · exact (ihΦ (fun c hc => h c (Or.inl hc)) k).2 hΦ
        · exact (ihΨ (fun c hc => h c (Or.inr hc)) k).2 hΨ

/-- Proposition 3.9 (1), idempotence. -/
theorem conj_idem (Ψ : Judgement Clock Var) : Ψ ∧ⱼ Ψ ≡ₚ Ψ := by
  intro σ P α k
  simp

/-- Proposition 3.9 (1), commutativity. -/
theorem conj_comm (Φ Ψ : Judgement Clock Var) : Φ ∧ⱼ Ψ ≡ₚ Ψ ∧ⱼ Φ := by
  intro σ P α k
  exact and_comm

/-- Proposition 3.9 (1), distribution of next over conjunction. -/
theorem next_conj (Φ Ψ : Judgement Clock Var) : Xⱼ (Φ ∧ⱼ Ψ) ≡ₚ (Xⱼ Φ) ∧ⱼ (Xⱼ Ψ) := by
  intro σ P α k
  simp only [satisfies]
  split <;> simp_all

/-- Proposition 3.9 (2), merging two parallel reset judgements. -/
theorem reset_conj_reset_equiv_union (Λ₁ Λ₂ : ClockResetSet Clock)
    (Φ Ψ : Judgement Clock Var) (hcon : Λ₁.Consistent Λ₂)
    (h₁₂ : Disjoint Λ₂.clocks (freeClocks (Λ₁ ·ⱼ Φ)))
    (h₂₁ : Disjoint Λ₁.clocks (freeClocks (Λ₂ ·ⱼ Ψ))) :
    (Λ₁ ·ⱼ Φ) ∧ⱼ (Λ₂ ·ⱼ Ψ) ≡ₚ (Λ₁.union Λ₂) ·ⱼ (Φ ∧ⱼ Ψ) := by
  intro σ P α k
  have hagree₁ : ∀ c ∈ freeClocks Φ,
      (Λ₁.union Λ₂).apply α c = Λ₁.apply α c := by
    intro c hc
    by_cases hc₁ : c ∈ Λ₁.clocks
    · exact ClockResetSet.apply_union_eq_left_of_mem Λ₁ Λ₂ α hc₁
    · have hc₂ : c ∉ Λ₂.clocks := by
        intro hc₂
        exact Set.disjoint_left.1 h₁₂ hc₂ ⟨hc, hc₁⟩
      exact ClockResetSet.apply_union_eq_left_of_not_mem Λ₁ Λ₂ α hc₂
  have hagree₂ : ∀ c ∈ freeClocks Ψ,
      (Λ₁.union Λ₂).apply α c = Λ₂.apply α c := by
    intro c hc
    by_cases hc₂ : c ∈ Λ₂.clocks
    · exact ClockResetSet.apply_union_eq_right_of_consistent Λ₁ Λ₂ hcon α hc₂
    · have hc₁ : c ∉ Λ₁.clocks := by
        intro hc₁
        exact Set.disjoint_left.1 h₂₁ hc₁ ⟨hc, hc₂⟩
      exact ClockResetSet.apply_union_eq_right_of_not_mem Λ₁ Λ₂ α hc₁
  have hΦ := satisfies_congr_of_agree hagree₁ σ P k
  have hΨ := satisfies_congr_of_agree hagree₂ σ P k
  change
    (((σ, P, Λ₁.apply α, k) ⊨ₚ Φ) ∧ ((σ, P, Λ₂.apply α, k) ⊨ₚ Ψ)) ↔
      ((σ, P, (Λ₁.union Λ₂).apply α, k) ⊨ₚ Φ) ∧
        ((σ, P, (Λ₁.union Λ₂).apply α, k) ⊨ₚ Ψ)
  exact and_congr hΦ.symm hΨ.symm

/-- Proposition 3.9 (2), pulling a nested reset out of a
conjunction. The manuscript states the same symmetric side conditions as for
`reset_conj_reset_equiv_union`; only the condition protecting `Φ` is needed
for this orientation. -/
theorem reset_conj_nested_equiv_union (Λ₁ Λ₂ : ClockResetSet Clock)
    (Φ Ψ : Judgement Clock Var) (hcon : Λ₁.Consistent Λ₂)
    (h₁₂ : Disjoint Λ₂.clocks (freeClocks (Λ₁ ·ⱼ Φ))) :
    Λ₁ ·ⱼ (Φ ∧ⱼ (Λ₂ ·ⱼ Ψ)) ≡ₚ (Λ₁.union Λ₂) ·ⱼ (Φ ∧ⱼ Ψ) := by
  intro σ P α k
  have hagree : ∀ c ∈ freeClocks Φ,
      (Λ₁.union Λ₂).apply α c = Λ₁.apply α c := by
    intro c hc
    by_cases hc₁ : c ∈ Λ₁.clocks
    · exact ClockResetSet.apply_union_eq_left_of_mem Λ₁ Λ₂ α hc₁
    · have hc₂ : c ∉ Λ₂.clocks := by
        intro hc₂
        exact Set.disjoint_left.1 h₁₂ hc₂ ⟨hc, hc₁⟩
      exact ClockResetSet.apply_union_eq_left_of_not_mem Λ₁ Λ₂ α hc₂
  have hΦ := satisfies_congr_of_agree hagree σ P k
  have hreset := ClockResetSet.apply_apply_eq_union Λ₁ Λ₂ hcon α
  change
    (((σ, P, Λ₁.apply α, k) ⊨ₚ Φ) ∧
        ((σ, P, Λ₂.apply (Λ₁.apply α), k) ⊨ₚ Ψ)) ↔
      ((σ, P, (Λ₁.union Λ₂).apply α, k) ⊨ₚ Φ) ∧
        ((σ, P, (Λ₁.union Λ₂).apply α, k) ⊨ₚ Ψ)
  rw [hreset]
  exact and_congr hΦ.symm Iff.rfl

/-- Fixed-marker judgement equivalence. The same marker test is included
on the left, so this is an unrestricted `Equivalent`, not an existential
choice of a marker after the context has been selected. -/
theorem plain_eventually_fixed_marker_equiv [DecidableEq Clock]
    (c : Clock) (m : Marker) (I : BoundedTimeInterval) (φ : Formula Var) :
    (Judgement.predicate (.plain (◇[(I : TimeInterval)] φ)) ∧ⱼ lty[m]) ≡ₚ
      (⟦c ↦ᶜ 0⟧ ·ⱼ ((↑[c, m]◇[I]φ : IntervalPredicate Clock Var) ∧ⱼ lty[m])) := by
  intro σ P α k
  by_cases hk : k.1 < P.size
  · by_cases hm : m = (P.interval ⟨k.1, hk⟩).leftBoundary
    · have h := satisfies_plain_eventually_iff_reset_upper_of_marker
        σ P α k hk c m I φ hm
      simpa only [satisfies, dif_pos hk, hm, and_true] using h
    · simp [satisfies, hk, Ne.symm hm]
  · simp [satisfies, hk]

theorem plain_always_fixed_marker_equiv [DecidableEq Clock]
    (c : Clock) (m : Marker) (I : BoundedTimeInterval) (φ : Formula Var) :
    (Judgement.predicate (.plain (□[(I : TimeInterval)] φ)) ∧ⱼ lty[m]) ≡ₚ
      (⟦c ↦ᶜ 0⟧ ·ⱼ ((↑[c, m]□[I]φ : IntervalPredicate Clock Var) ∧ⱼ lty[m])) := by
  intro σ P α k
  by_cases hk : k.1 < P.size
  · by_cases hm : m = (P.interval ⟨k.1, hk⟩).leftBoundary
    · have h := satisfies_plain_always_iff_reset_upper_of_marker
        σ P α k hk c m I φ hm
      simpa only [satisfies, dif_pos hk, hm, and_true] using h
    · simp [satisfies, hk, Ne.symm hm]
  · simp [satisfies, hk]

end STLTableau
