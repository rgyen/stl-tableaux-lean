/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Syntax.Judgements

/-! Upper and bounded eventuality propagation for residual satisfaction. -/

namespace STLTableau.IntervalPredicate
open scoped STL
variable {Clock Var : Type*}

/-- If advancing to `K` preserves the shifted left endpoint and `K` extends
strictly beyond `J`, the `↑` scope declared on `J` is contained in the one
declared on `K`. -/
theorem upperScope_subset_nextUpperScope (J K : MarkedInterval)
    (α β : ClockValuation Clock) (c : Clock) (b : Marker)
    (hleft : J.left - (α c : ℝ) = K.left - (β c : ℝ))
    (hright : J.right < K.right) :
    (⟨b, J.left - α c, J.right, J.rightBoundary⟩ : Scope).carrier ⊆
      (⟨b, K.left - β c, K.right, K.rightBoundary⟩ : Scope).carrier := by
  intro x hx
  change MarkedInterval.Mem
    ⟨J.left - α c, J.right, b, J.rightBoundary⟩ x at hx
  change MarkedInterval.Mem
    ⟨K.left - β c, K.right, b, K.rightBoundary⟩ x
  constructor
  · simpa [hleft] using hx.1
  · exact Or.inl ((MarkedInterval.le_right_of_mem hx).trans_lt hright)

/-- On a nonempty current interval, satisfaction of an `↑` `◇`
implies satisfaction of the corresponding `↑↓` `◇`.  This is the
eventuality case of Lemma 3.11 (1). -/
theorem satisfies_bounded_eventually_of_upper
    (σ : FiniteSignal Var) (J : MarkedInterval) (α : ClockValuation Clock)
    (c d : Clock) (b b' : Marker) (I : BoundedTimeInterval) (φ : Formula Var)
    (hJ : J.carrier.Nonempty)
    (h : (σ,J,α)⊨ᵢ(↑[c,b]◇[I]φ)) :
    (σ,J,α)⊨ᵢ(↑↓[c,d,b,b']◇[I]φ) := by
  intro t ht
  exact h t (boundedScope_subset_upperScope J α c d b b' hJ ht)

/-- Satisfaction of the `↑` form of `◇` propagates from the next interval
back to the current one when clock elapse preserves the shifted left endpoint.
This is the semantic core of Lemma 3.11 (2). -/
theorem satisfies_upper_eventually_of_next
    (σ : FiniteSignal Var) (J K : MarkedInterval)
    (α β : ClockValuation Clock) (c : Clock) (b : Marker)
    (I : BoundedTimeInterval) (φ : Formula Var)
    (hleft : J.left - (α c : ℝ) = K.left - (β c : ℝ))
    (hright : J.right < K.right) (hadvance : J.left < K.left)
    (h : (σ,K,β)⊨ᵢ(↑[c,b]◇[I]φ)) :
    (σ,J,α)⊨ᵢ(↑[c,b]◇[I]φ) := by
  intro t ht
  obtain ⟨t', ht'I, ht'K, ht'φ⟩ := h t
    (upperScope_subset_nextUpperScope J K α β c b hleft hright ht)
  refine ⟨t', ht'I, ?_, ht'φ⟩
  rcases ht'K with hlt | ⟨heq, _⟩
  · exact Or.inl (hadvance.trans hlt)
  · exact Or.inl (hadvance.trans_eq heq)

/-- Singleton-safe version of backward `↑` `◇` propagation. The
complementary markers exclude the shared endpoint from `J` when `K` is a singleton. -/
theorem satisfies_upper_eventually_of_adjacent
    (σ : FiniteSignal Var) (J K : MarkedInterval)
    (α β : ClockValuation Clock) (c : Clock) (b : Marker)
    (I : BoundedTimeInterval) (φ : Formula Var)
    (hJ : J.carrier.Nonempty) (hK : K.carrier.Nonempty)
    (hadj : J.right = K.left)
    (hm : J.rightBoundary = Marker.complement K.leftBoundary)
    (hc : J.left - (α c : ℝ) = K.left - (β c : ℝ))
    (h : (σ,K,β)⊨ᵢ(↑[c,b]◇[I]φ)) :
    (σ,J,α)⊨ᵢ(↑[c,b]◇[I]φ) := by
  intro t ht
  have htK : t ∈ scope K β (↑[c,b]◇[I]φ) := by
    change MarkedInterval.Mem ⟨J.left - α c, J.right, b, J.rightBoundary⟩ t at ht
    change MarkedInterval.Mem ⟨K.left - β c, K.right, b, K.rightBoundary⟩ t
    constructor
    · simpa only [hc] using ht.1
    · rcases (MarkedInterval.nonempty_iff K).1 hK with hlt | ⟨heq, hmarkers⟩
      · exact Or.inl ((MarkedInterval.le_right_of_mem ht).trans_lt (hadj ▸ hlt))
      · have hclosed := ((Marker.includes_conj _ _).1 hmarkers).1
        rcases ht.2 with hlt | ⟨_, hinc⟩
        · exact Or.inl (hlt.trans_eq (hadj.trans heq))
        · rw [hm] at hinc
          exact ((Marker.includes_complement _).1 hinc hclosed).elim
  obtain ⟨t', ht'I, ht'K, ht'φ⟩ := h t htK
  exact ⟨t', ht'I, inCurrentSuffix_of_adjacent J K hJ hadj ht'K, ht'φ⟩

end STLTableau.IntervalPredicate

namespace STLTableau.Judgement
open scoped STL
variable {Clock Var : Type*}

/-- Eventuality case of Lemma 3.11 (1), at a valid
partition position, including singleton pieces. -/
theorem satisfies_bounded_eventually_of_upper_at
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Position P) (hk : k.1 < P.size)
    (c d : Clock) (b b' : Marker) (I : BoundedTimeInterval) (φ : Formula Var)
    (h : (σ,P,α,k)⊨ⱼ((↑[c,b]◇[I]φ : IntervalPredicate Clock Var) :
      Judgement Clock Var)) :
    (σ,P,α,k)⊨ⱼ((↑↓[c,d,b,b']◇[I]φ : IntervalPredicate Clock Var) :
        Judgement Clock Var) := by
  simp only [Satisfies, dif_pos hk] at h ⊢
  exact IntervalPredicate.satisfies_bounded_eventually_of_upper
    σ (P.interval ⟨k.1, hk⟩) α c d b b' I φ (P.nonempty _) h

/-- Lemma 3.11(2) at consecutive partition intervals. Satisfaction of the next
eventually predicate in the `↑` form entails satisfaction of the same
predicate at the current position. -/
theorem satisfies_upper_eventually_of_next_at
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Position P)
    (hkNext : k.1 + 1 < P.size) (c : Clock) (b : Marker)
    (I : BoundedTimeInterval) (φ : Formula Var)
    (h : (σ,P,α,k)⊨ⱼ(Xⱼ
      ((↑[c,b]◇[I]φ : IntervalPredicate Clock Var) : Judgement Clock Var))) :
    (σ,P,α,k)⊨ⱼ((↑[c,b]◇[I]φ : IntervalPredicate Clock Var) :
      Judgement Clock Var) := by
  have hk : k.1 < P.size := by omega
  let i : Fin P.size := ⟨k.1, hk⟩
  let j : Fin P.size := ⟨k.1 + 1, hkNext⟩
  let β := ClockResetSet.elapse α (duration P i)
  have hadj : (P.interval i).right = (P.interval j).left := by
    simpa [i, j] using P.adjacent_right_eq_left i (by simpa [i] using hkNext)
  have hleft : (P.interval i).left - (α c : ℝ) =
      (P.interval j).left - (β c : ℝ) := by
    exact (next_left_sub_elapse_eq P α i (by simpa [i] using hkNext) c).symm
  have hm : (P.interval i).rightBoundary =
      Marker.complement (P.interval j).leftBoundary :=
    P.adjacent_rightBoundary_eq_complement_leftBoundary i hkNext
  simp only [Satisfies, dif_pos hk, dif_pos hkNext] at h ⊢
  exact IntervalPredicate.satisfies_upper_eventually_of_adjacent
    σ (P.interval i) (P.interval j) α β c b I φ
    (P.nonempty i) (P.nonempty j) hadj hm hleft h

/-- The full judgement implication of Lemma 3.11 (2),
including singleton intervals and terminal positions. -/
theorem next_upper_eventually_implies_upper
    (c : Clock) (b : Marker) (I : BoundedTimeInterval) (φ : Formula Var) :
    (Xⱼ ((↑[c,b]◇[I]φ : IntervalPredicate Clock Var) :
      Judgement Clock Var)) ⇒ⱼ
      ((↑[c,b]◇[I]φ : IntervalPredicate Clock Var) : Judgement Clock Var) := by
  intro σ P α k h
  by_cases hkNext : k.1 + 1 < P.size
  · exact satisfies_upper_eventually_of_next_at σ P α k hkNext c b I φ h
  · by_cases hk : k.1 < P.size
    · simp only [Satisfies, dif_pos hk, dif_neg hkNext] at h
    · simp only [Satisfies, dif_neg hk] at h

/-- Full eventuality case of Lemma 3.11 (1). -/
theorem upper_eventually_implies_bounded
    (c d : Clock) (b b' : Marker) (I : BoundedTimeInterval) (φ : Formula Var) :
    ((↑[c,b]◇[I]φ : IntervalPredicate Clock Var) : Judgement Clock Var) ⇒ⱼ
      ((↑↓[c,d,b,b']◇[I]φ : IntervalPredicate Clock Var) : Judgement Clock Var) := by
  intro σ P α k h
  by_cases hk : k.1 < P.size
  · exact satisfies_bounded_eventually_of_upper_at σ P α k hk c d b b' I φ h
  · simp only [Satisfies, dif_neg hk] at h

end STLTableau.Judgement
