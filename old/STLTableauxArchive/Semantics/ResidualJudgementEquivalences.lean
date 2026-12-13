/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Semantics.Predicates.ResidualResetSplit
import STLTableaux.Syntax.Judgements

/-! Structural and fixed-marker equivalences for residual judgement satisfaction. -/

namespace STLTableau.Judgement

open scoped STL

variable {Clock Var : Type*}

/-- Semantic equivalence of judgements. -/
def Equivalent (Φ Ψ : Judgement Clock Var) : Prop :=
  ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Position P),
    ((σ, P, α, k) ⊨ⱼ Φ) ↔ ((σ, P, α, k) ⊨ⱼ Ψ)

scoped[STL] infix:50 " ≡ⱼ " => STLTableau.Judgement.Equivalent

/-- Interval-predicate satisfaction depends only on its occurring clocks. -/
private theorem predicate_satisfies_congr {p : IntervalPredicate Clock Var}
    {α β : ClockValuation Clock} (h : ∀ c ∈ predicateClocks p, α c = β c)
    (σ : FiniteSignal Var) (J : MarkedInterval) :
    ((σ, J, α) ⊨ᵢ p) ↔ ((σ, J, β) ⊨ᵢ p) := by
  cases p with
  | plain φ => rfl
  | upper c b kind I φ =>
      have hc : α c = β c := h c (by simp [predicateClocks])
      cases kind <;> simp [IntervalPredicate.Satisfies, IntervalPredicate.scope, hc]
  | bounded c d b b' kind I φ =>
      have hc : α c = β c := h c (by simp [predicateClocks])
      have hd : α d = β d := h d (by simp [predicateClocks])
      cases kind <;> simp [IntervalPredicate.Satisfies, IntervalPredicate.scope, hc, hd]

/-- Satisfaction depends only on the free clocks of a judgement. -/
theorem satisfies_congr_of_agree {Ψ : Judgement Clock Var}
    {α β : ClockValuation Clock} (h : ∀ c ∈ freeClocks Ψ, α c = β c)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (k : Position P) :
    ((σ, P, α, k) ⊨ⱼ Ψ) ↔ ((σ, P, β, k) ⊨ⱼ Ψ) := by
  induction Ψ generalizing α β k with
  | terminal => rfl
  | clock c r a =>
      have hc := h c (by simp [freeClocks])
      simp [Satisfies, hc]
  | leftMarker m => rfl
  | predicate p =>
      simp only [Satisfies]
      split
      · exact predicate_satisfies_congr h σ _
      · rfl
  | next Ψ ih =>
      simp only [Satisfies]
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
theorem conj_idem (Ψ : Judgement Clock Var) : Ψ ∧ⱼ Ψ ≡ⱼ Ψ := by
  intro σ P α k
  simp

/-- Proposition 3.9 (1), commutativity. -/
theorem conj_comm (Φ Ψ : Judgement Clock Var) : Φ ∧ⱼ Ψ ≡ⱼ Ψ ∧ⱼ Φ := by
  intro σ P α k
  exact and_comm

/-- Proposition 3.9 (1), distribution of next over conjunction. -/
theorem next_conj (Φ Ψ : Judgement Clock Var) : Xⱼ (Φ ∧ⱼ Ψ) ≡ⱼ (Xⱼ Φ) ∧ⱼ (Xⱼ Ψ) := by
  intro σ P α k
  simp only [Satisfies]
  split <;> simp_all

/-- Proposition 3.9 (2), merging two parallel reset judgements. -/
theorem reset_conj_reset_equiv_union (Λ₁ Λ₂ : ClockResetSet Clock)
    (Φ Ψ : Judgement Clock Var) (hcon : Λ₁.Consistent Λ₂)
    (h₁₂ : Disjoint Λ₂.clocks (freeClocks (Λ₁ ·ⱼ Φ)))
    (h₂₁ : Disjoint Λ₁.clocks (freeClocks (Λ₂ ·ⱼ Ψ))) :
    (Λ₁ ·ⱼ Φ) ∧ⱼ (Λ₂ ·ⱼ Ψ) ≡ⱼ (Λ₁.union Λ₂) ·ⱼ (Φ ∧ⱼ Ψ) := by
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
    (((σ, P, Λ₁.apply α, k) ⊨ⱼ Φ) ∧ ((σ, P, Λ₂.apply α, k) ⊨ⱼ Ψ)) ↔
      ((σ, P, (Λ₁.union Λ₂).apply α, k) ⊨ⱼ Φ) ∧
        ((σ, P, (Λ₁.union Λ₂).apply α, k) ⊨ⱼ Ψ)
  exact and_congr hΦ.symm hΨ.symm

/-- Proposition 3.9 (2), pulling a nested reset out of a
conjunction. The manuscript states the same symmetric side conditions as for
`reset_conj_reset_equiv_union`; only the condition protecting `Φ` is needed
for this orientation. -/
theorem reset_conj_nested_equiv_union (Λ₁ Λ₂ : ClockResetSet Clock)
    (Φ Ψ : Judgement Clock Var) (hcon : Λ₁.Consistent Λ₂)
    (h₁₂ : Disjoint Λ₂.clocks (freeClocks (Λ₁ ·ⱼ Φ))) :
    Λ₁ ·ⱼ (Φ ∧ⱼ (Λ₂ ·ⱼ Ψ)) ≡ⱼ (Λ₁.union Λ₂) ·ⱼ (Φ ∧ⱼ Ψ) := by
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
    (((σ, P, Λ₁.apply α, k) ⊨ⱼ Φ) ∧
        ((σ, P, Λ₂.apply (Λ₁.apply α), k) ⊨ⱼ Ψ)) ↔
      ((σ, P, (Λ₁.union Λ₂).apply α, k) ⊨ⱼ Φ) ∧
        ((σ, P, (Λ₁.union Λ₂).apply α, k) ⊨ⱼ Ψ)
  rw [hreset]
  exact and_congr hΦ.symm Iff.rfl

/-- Part (1), with the marker fixed before the semantic context. -/
theorem satisfies_plain_always_iff_reset_upper_of_marker
    [DecidableEq Clock] (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Position P) (hk : k.1 < P.size) (c : Clock) (m : Marker)
    (I : BoundedTimeInterval) (φ : Formula Var)
    (hm : m = (P.interval ⟨k.1, hk⟩).leftBoundary) :
    ((σ,P,α,k) ⊨ⱼ (Judgement.predicate (.plain (□[(I : TimeInterval)] φ)))) ↔
    ((σ,P,α,k) ⊨ⱼ (⟦c ↦ᶜ 0⟧ ·ⱼ
      ((↑[c,m]□[I]φ : IntervalPredicate Clock Var) ∧ⱼ lty[m]))) := by
  rw [satisfies_plain_always_iff_reset_upper]
  constructor
  · rintro ⟨b, hb⟩
    have heq : (P.interval ⟨k.1, hk⟩).leftBoundary = b := by
      simpa only [Satisfies, dif_pos hk] using hb.2
    simpa only [hm.trans heq] using hb
  · intro h
    exact ⟨m, h⟩

/-- Fixed-marker judgement equivalence. The same marker test is included
on the left, so this is an unrestricted `Equivalent`, not an existential
choice of a marker after the context has been selected. -/
theorem plain_eventually_fixed_marker_equiv [DecidableEq Clock]
    (c : Clock) (m : Marker) (I : BoundedTimeInterval) (φ : Formula Var) :
    (Judgement.predicate (.plain (◇[(I : TimeInterval)] φ)) ∧ⱼ lty[m]) ≡ⱼ
      (⟦c ↦ᶜ 0⟧ ·ⱼ ((↑[c,m]◇[I]φ : IntervalPredicate Clock Var) ∧ⱼ lty[m])) := by
  intro σ P α k
  by_cases hk : k.1 < P.size
  · by_cases hm : m = (P.interval ⟨k.1, hk⟩).leftBoundary
    · have h := satisfies_plain_eventually_iff_reset_upper_of_marker
        σ P α k hk c m I φ hm
      simpa only [Satisfies, dif_pos hk, hm, and_true] using h
    · simp [Satisfies, hk, Ne.symm hm]
  · simp [Satisfies, hk]

theorem plain_always_fixed_marker_equiv [DecidableEq Clock]
    (c : Clock) (m : Marker) (I : BoundedTimeInterval) (φ : Formula Var) :
    (Judgement.predicate (.plain (□[(I : TimeInterval)] φ)) ∧ⱼ lty[m]) ≡ⱼ
      (⟦c ↦ᶜ 0⟧ ·ⱼ ((↑[c,m]□[I]φ : IntervalPredicate Clock Var) ∧ⱼ lty[m])) := by
  intro σ P α k
  by_cases hk : k.1 < P.size
  · by_cases hm : m = (P.interval ⟨k.1, hk⟩).leftBoundary
    · have h := satisfies_plain_always_iff_reset_upper_of_marker
        σ P α k hk c m I φ hm
      simpa only [Satisfies, dif_pos hk, hm, and_true] using h
    · simp [Satisfies, hk, Ne.symm hm]
  · simp [Satisfies, hk]

/-- Judgement equivalence restricted to valuations satisfying the stated
clock condition. Marker parameters remain fixed in both judgements. -/
def EquivalentUnder (H : ClockValuation Clock → Prop)
    (Φ Ψ : Judgement Clock Var) : Prop :=
  ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Position P), H α →
    (((σ,P,α,k) ⊨ⱼ Φ) ↔ ((σ,P,α,k) ⊨ⱼ Ψ))

/-- Split a predicate for eventually in the `↑` form into an `↑↓` predicate
and an unclocked predicate for the current interval. The judgement
`lty[m]` selects the current marker. -/
theorem satisfies_upper_eventually_iff_reset_bounded_and_plain
    [DecidableEq Clock] (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Position P) (hk : k.1 < P.size) (c d : Clock) (b : Marker)
    (I : BoundedTimeInterval) (φ : Formula Var) (hcd : c ≠ d)
    (hmarker : (α c : ℝ) = 0 →
      (P.interval ⟨k.1, hk⟩).leftBoundary.Includes → b.Includes) :
    ((σ, P, α, k) ⊨ⱼ
      ((↑[c, b] ◇[I] φ : IntervalPredicate Clock Var) : Judgement Clock Var)) ↔
    ∃ m : Marker,
      ((σ, P, α, k) ⊨ⱼ
        ((⟦d ↦ᶜ 0⟧ ·ⱼ
          ((↑↓[c, d, b, ¬ₘ m] ◇[I] φ : IntervalPredicate Clock Var) ∧ⱼ lty[m])) ∧ⱼ
          (IntervalPredicate.plain (◇[(I : TimeInterval)] φ) :
            IntervalPredicate Clock Var))) := by
  let i : Fin P.size := ⟨k.1, hk⟩
  let J := P.interval i
  let β := ⟦d ↦ᶜ 0⟧.apply α
  have hβc : β c = α c := by
    exact ClockResetSet.apply_singleton_of_ne (c := d) (d := c) 0 α hcd
  have hDomain : J.carrier ⊆ σ.domain := by
    intro t ht
    rw [← P.covers]
    exact Set.mem_iUnion.2 ⟨i, ht⟩
  have hUpper : ((σ, J, α) ⊨ᵢ (↑[c, b] ◇[I] φ)) ↔
      ((σ, J, β) ⊨ᵢ (↑[c, b] ◇[I] φ)) := by
    apply predicate_satisfies_congr
    intro e he
    have : e = c := by simpa [predicateClocks] using he
    subst e
    exact hβc.symm
  have hcore := IntervalPredicate.satisfies_upper_eventually_iff_bounded_and_plain
    σ J β c d b I φ (by simp [β]) (P.nonempty i)
    (by
      intro hc hm
      apply hmarker
      · simpa [hβc] using hc
      · exact hm)
    hDomain
  simp only [Satisfies, dif_pos hk]
  dsimp [i, J] at hUpper hcore ⊢
  constructor
  · intro h
    obtain ⟨hbounded, hplain⟩ := hcore.1 (hUpper.1 h)
    refine ⟨(P.interval ⟨k.1, hk⟩).leftBoundary, ?_⟩
    exact ⟨⟨hbounded, rfl⟩, hplain⟩
  · rintro ⟨m, ⟨⟨hbounded, hm⟩, hplain⟩⟩
    subst m
    exact hUpper.2 (hcore.2 ⟨hbounded, hplain⟩)

/-- Split a predicate for always in the `↑` form into an `↑↓` predicate
and an unclocked predicate for the current interval. -/
theorem satisfies_upper_always_iff_reset_bounded_and_plain
    [DecidableEq Clock] (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Position P) (hk : k.1 < P.size) (c d : Clock) (b : Marker)
    (I : BoundedTimeInterval) (φ : Formula Var) (hcd : c ≠ d)
    (hmarker : (α c : ℝ) = 0 →
      (P.interval ⟨k.1, hk⟩).leftBoundary.Includes → b.Includes) :
    ((σ, P, α, k) ⊨ⱼ
      ((↑[c, b] □[I] φ : IntervalPredicate Clock Var) : Judgement Clock Var)) ↔
    ∃ m : Marker,
      ((σ, P, α, k) ⊨ⱼ
        ((⟦d ↦ᶜ 0⟧ ·ⱼ
          ((↑↓[c, d, b, ¬ₘ m] □[I] φ : IntervalPredicate Clock Var) ∧ⱼ lty[m])) ∧ⱼ
          (IntervalPredicate.plain (□[(I : TimeInterval)] φ) :
            IntervalPredicate Clock Var))) := by
  let i : Fin P.size := ⟨k.1, hk⟩
  let J := P.interval i
  let β := ⟦d ↦ᶜ 0⟧.apply α
  have hβc : β c = α c := by
    exact ClockResetSet.apply_singleton_of_ne (c := d) (d := c) 0 α hcd
  have hDomain : J.carrier ⊆ σ.domain := by
    intro t ht
    rw [← P.covers]
    exact Set.mem_iUnion.2 ⟨i, ht⟩
  have hUpper : ((σ, J, α) ⊨ᵢ (↑[c, b] □[I] φ)) ↔
      ((σ, J, β) ⊨ᵢ (↑[c, b] □[I] φ)) := by
    apply predicate_satisfies_congr
    intro e he
    have : e = c := by simpa [predicateClocks] using he
    subst e
    exact hβc.symm
  have hcore := IntervalPredicate.satisfies_upper_always_iff_bounded_and_plain
    σ J β c d b I φ (by simp [β]) (P.nonempty i)
    (by
      intro hc hm
      apply hmarker
      · simpa [hβc] using hc
      · exact hm)
    hDomain
  simp only [Satisfies, dif_pos hk]
  dsimp [i, J] at hUpper hcore ⊢
  constructor
  · intro h
    obtain ⟨hbounded, hplain⟩ := hcore.1 (hUpper.1 h)
    refine ⟨(P.interval ⟨k.1, hk⟩).leftBoundary, ?_⟩
    exact ⟨⟨hbounded, rfl⟩, hplain⟩
  · rintro ⟨m, ⟨⟨hbounded, hm⟩, hplain⟩⟩
    subst m
    exact hUpper.2 (hcore.2 ⟨hbounded, hplain⟩)

/-- Split the `↑` form into `↑↓` and unclocked predicates at a fixed current
marker, assuming endpoint compatibility. -/
theorem satisfies_upper_eventually_iff_reset_bounded_and_plain_of_marker
    [DecidableEq Clock] (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Position P) (hk : k.1 < P.size) (c d : Clock) (b m : Marker)
    (I : BoundedTimeInterval) (φ : Formula Var) (hcd : c ≠ d)
    (hm : m = (P.interval ⟨k.1, hk⟩).leftBoundary)
    (hmarker : (α c : ℝ) = 0 → m.Includes → b.Includes) :
    ((σ,P,α,k) ⊨ⱼ ((↑[c,b]◇[I]φ : IntervalPredicate Clock Var) : Judgement Clock Var)) ↔
    ((σ,P,α,k) ⊨ⱼ ((⟦d ↦ᶜ 0⟧ ·ⱼ
      ((↑↓[c,d,b,¬ₘ m]◇[I]φ : IntervalPredicate Clock Var) ∧ⱼ lty[m])) ∧ⱼ
      (IntervalPredicate.plain (◇[(I : TimeInterval)] φ) : IntervalPredicate Clock Var))) := by
  rw [satisfies_upper_eventually_iff_reset_bounded_and_plain
    σ P α k hk c d b I φ hcd (by simpa only [← hm] using hmarker)]
  constructor
  · rintro ⟨q, hq⟩
    have heq : (P.interval ⟨k.1, hk⟩).leftBoundary = q := by
      simpa only [Satisfies, dif_pos hk] using hq.1.2
    simpa only [hm.trans heq] using hq
  · intro h
    exact ⟨m, h⟩

/-- Split the `↑` form into `↑↓` and unclocked predicates at a fixed current
marker, assuming endpoint compatibility. -/
theorem satisfies_upper_always_iff_reset_bounded_and_plain_of_marker
    [DecidableEq Clock] (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Position P) (hk : k.1 < P.size) (c d : Clock) (b m : Marker)
    (I : BoundedTimeInterval) (φ : Formula Var) (hcd : c ≠ d)
    (hm : m = (P.interval ⟨k.1, hk⟩).leftBoundary)
    (hmarker : (α c : ℝ) = 0 → m.Includes → b.Includes) :
    ((σ,P,α,k) ⊨ⱼ ((↑[c,b]□[I]φ : IntervalPredicate Clock Var) : Judgement Clock Var)) ↔
    ((σ,P,α,k) ⊨ⱼ ((⟦d ↦ᶜ 0⟧ ·ⱼ
      ((↑↓[c,d,b,¬ₘ m]□[I]φ : IntervalPredicate Clock Var) ∧ⱼ lty[m])) ∧ⱼ
      (IntervalPredicate.plain (□[(I : TimeInterval)] φ) : IntervalPredicate Clock Var))) := by
  rw [satisfies_upper_always_iff_reset_bounded_and_plain
    σ P α k hk c d b I φ hcd (by simpa only [← hm] using hmarker)]
  constructor
  · rintro ⟨q, hq⟩
    have heq : (P.interval ⟨k.1, hk⟩).leftBoundary = q := by
      simpa only [Satisfies, dif_pos hk] using hq.1.2
    simpa only [hm.trans heq] using hq
  · intro h
    exact ⟨m, h⟩

/-- Split the `↑` form into `↑↓` and unclocked predicates with a current-marker
test. -/
theorem upper_eventually_fixed_marker_equiv [DecidableEq Clock]
    (c d : Clock) (b m : Marker) (I : BoundedTimeInterval) (φ : Formula Var)
    (hcd : c ≠ d) :
    EquivalentUnder (Clock := Clock) (Var := Var) (fun α => (α c : ℝ) = 0 → m.Includes → b.Includes)
      ((↑[c,b]◇[I]φ : IntervalPredicate Clock Var) ∧ⱼ lty[m])
      ((⟦d ↦ᶜ 0⟧ ·ⱼ
        ((↑↓[c,d,b,¬ₘ m]◇[I]φ : IntervalPredicate Clock Var) ∧ⱼ lty[m])) ∧ⱼ
        (IntervalPredicate.plain (◇[(I : TimeInterval)] φ) : IntervalPredicate Clock Var)) := by
  intro σ P α k hmarker
  by_cases hk : k.1 < P.size
  · by_cases hm : m = (P.interval ⟨k.1, hk⟩).leftBoundary
    · have h := satisfies_upper_eventually_iff_reset_bounded_and_plain_of_marker
        σ P α k hk c d b m I φ hcd hm hmarker
      simpa only [Satisfies, dif_pos hk, hm, and_true] using h
    · simp [Satisfies, hk, Ne.symm hm]
  · simp [Satisfies, hk]

/-- Split the `↑` form into `↑↓` and unclocked predicates with a current-marker
test. -/
theorem upper_always_fixed_marker_equiv [DecidableEq Clock]
    (c d : Clock) (b m : Marker) (I : BoundedTimeInterval) (φ : Formula Var)
    (hcd : c ≠ d) :
    EquivalentUnder (Clock := Clock) (Var := Var) (fun α => (α c : ℝ) = 0 → m.Includes → b.Includes)
      ((↑[c,b]□[I]φ : IntervalPredicate Clock Var) ∧ⱼ lty[m])
      ((⟦d ↦ᶜ 0⟧ ·ⱼ
        ((↑↓[c,d,b,¬ₘ m]□[I]φ : IntervalPredicate Clock Var) ∧ⱼ lty[m])) ∧ⱼ
        (IntervalPredicate.plain (□[(I : TimeInterval)] φ) : IntervalPredicate Clock Var)) := by
  intro σ P α k hmarker
  by_cases hk : k.1 < P.size
  · by_cases hm : m = (P.interval ⟨k.1, hk⟩).leftBoundary
    · have h := satisfies_upper_always_iff_reset_bounded_and_plain_of_marker
        σ P α k hk c d b m I φ hcd hm hmarker
      simpa only [Satisfies, dif_pos hk, hm, and_true] using h
    · simp [Satisfies, hk, Ne.symm hm]
  · simp [Satisfies, hk]

end STLTableau.Judgement
