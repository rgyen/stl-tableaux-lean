/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import Batteries.Tactic.OpenPrivate
import STLTableaux.Rules.Finite.Transitions
import STLTableaux.Semantics.Predicates.UnboundedJudgements

/-! Predicate and judgement merge under the original overlap condition. -/

namespace STLTableau
open scoped STL
open STLTableau.IntervalPredicate
variable {Clock Var : Type*}

/-- Original overlap specialization of Lemma 3.12, retained for compatibility. -/
theorem predicate_merge (σ : FiniteSignal Var) (J : MarkedInterval)
    (α : ClockValuation Clock) (c₁ d₁ c₂ : Clock) (b₁ q₁ b₂ : Marker)
    (kind : TemporalKind) (I : BoundedTimeInterval) (φ : Formula Var)
    (hne : J.carrier.Nonempty)
    (hjoin : (α d₁ : ℝ) <[Marker.conj q₁ b₂] (α c₂ : ℝ))
    (hleft : (α c₂ : ℝ) <[Marker.imp b₂ b₁] (α c₁ : ℝ)) :
    (predicateSatisfies σ J α (.bounded c₁ d₁ b₁ q₁ kind I φ) ∧
      predicateSatisfies σ J α (.upper c₂ b₂ kind I φ)) ↔
      predicateSatisfies σ J α (.upper c₁ b₁ kind I φ) := by
  have hl : (α c₂ : ℝ) < α c₁ ∨
      ((α c₂ : ℝ) = α c₁ ∧ (b₂.Includes → b₁.Includes)) := by
    simpa only [MarkedLT, Marker.includes_imp] using hleft
  have hj : (α d₁ : ℝ) < α c₂ ∨
      ((α d₁ : ℝ) = α c₂ ∧ (q₁.Includes ∨ b₂.Includes)) := by
    rcases hjoin with h | ⟨h, hm⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, Or.inl ((Marker.includes_conj _ _).1 hm).1⟩
  rw [bounded_temporal, upper_temporal, upper_temporal]
  apply temporal_union σ kind I φ
  · cases kind <;> exact carrier_union_bounded_upper J α c₁ d₁ c₂ b₁ q₁ b₂ hne hl hj
  · cases kind <;> exact carrier_union_bounded_upper_alwaysRegion J α c₁ d₁ c₂ b₁ q₁ b₂ I hne hl hj

/-- Original overlap specialization, including the terminal position.
The extended manuscript statement is `Section3.Judgement.predicate_merge_connected`. -/
theorem merge_at (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P)
    (c₁ d₁ c₂ : Clock) (b₁ q₁ b₂ : Marker) (kind : TemporalKind)
    (I : BoundedTimeInterval) (φ : Formula Var)
    (hjoin : (α d₁ : ℝ) <[Marker.conj q₁ b₂] (α c₂ : ℝ))
    (hleft : (α c₂ : ℝ) <[Marker.imp b₂ b₁] (α c₁ : ℝ)) :
    satisfies σ P α k
      (.conj (.predicate (.bounded c₁ d₁ b₁ q₁ kind I φ))
        (.predicate (.upper c₂ b₂ kind I φ))) ↔
      satisfies σ P α k (.predicate (.upper c₁ b₁ kind I φ)) := by
  by_cases hk : k.1 < P.size
  · simp only [satisfies, dif_pos hk]
    exact predicate_merge σ _ α c₁ d₁ c₂ b₁ q₁ b₂ kind I φ (P.nonempty _) hjoin hleft
  · simp [satisfies, hk]

end STLTableau

namespace STLTableau.UnboundedClocked
open scoped STL
open STLTableau.IntervalPredicate
variable {Clock Var : Type*}

open private finite_upper finite_bounded
  from STLTableaux.Semantics.Predicates.UnboundedProperties in
/-- Original overlap specialization for unbounded timing.
The extended connected statement is `predicate_merge_connected`. -/
theorem predicate_merge (σ : FiniteSignal Var) (J : MarkedInterval)
    (α : ClockValuation Clock) (c₁ d₁ c₂ : Clock) (b₁ q₁ b₂ : Marker)
    (kind : TemporalKind) (a : NNReal) (φ : Formula Var) (hne : J.carrier.Nonempty)
    (hjoin : (α d₁ : ℝ) <[Marker.conj q₁ b₂] (α c₂ : ℝ))
    (hleft : (α c₂ : ℝ) <[Marker.imp b₂ b₁] (α c₁ : ℝ)) :
    (satisfies σ J α (.bounded c₁ d₁ b₁ q₁ kind a φ) ∧
      satisfies σ J α (.upper c₂ b₂ kind a φ)) ↔
      satisfies σ J α (.upper c₁ b₁ kind a φ) := by
  let L : ℝ := (α c₁ : ℝ) + (α d₁ : ℝ) + (α c₂ : ℝ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hc₁ : (α c₁ : ℝ) ≤ L := by
    dsimp [L]; linarith [(α d₁).coe_nonneg, (α c₂).coe_nonneg]
  have hd₁ : (α d₁ : ℝ) ≤ L := by
    dsimp [L]; linarith [(α c₁).coe_nonneg, (α c₂).coe_nonneg]
  have hc₂ : (α c₂ : ℝ) ≤ L := by
    dsimp [L]; linarith [(α c₁).coe_nonneg, (α d₁).coe_nonneg]
  have hJ : J.left ≤ J.right := by
    obtain ⟨t, ht⟩ := hne
    exact (MarkedInterval.left_le_of_mem ht).trans (MarkedInterval.le_right_of_mem ht)
  rw [finite_bounded σ J α c₁ d₁ b₁ q₁ kind a φ L hL hc₁ hd₁,
    finite_upper σ J α c₂ b₂ kind a φ L hL hc₂ hJ,
    finite_upper σ J α c₁ b₁ kind a φ L hL hc₁ hJ]
  exact STLTableau.predicate_merge σ J α c₁ d₁ c₂ b₁ q₁ b₂ kind _ φ hne hjoin hleft

/-- Merge, including terminal positions. -/
theorem merge_at (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P)
    (c₁ d₁ c₂ : Clock) (b₁ q₁ b₂ : Marker) (kind : TemporalKind)
    (a : NNReal) (φ : Formula Var)
    (hjoin : (α d₁ : ℝ) <[Marker.conj q₁ b₂] (α c₂ : ℝ))
    (hleft : (α c₂ : ℝ) <[Marker.imp b₂ b₁] (α c₁ : ℝ)) :
    Node.holds σ P α k
      (.conj (.predicate (.bounded c₁ d₁ b₁ q₁ kind a φ))
        (.predicate (.upper c₂ b₂ kind a φ))) ↔
      Node.holds σ P α k (.predicate (.upper c₁ b₁ kind a φ)) := by
  by_cases hk : k.1 < P.size
  · simp only [Node.holds, dif_pos hk]
    exact predicate_merge σ _ α c₁ d₁ c₂ b₁ q₁ b₂ kind a φ (P.nonempty _) hjoin hleft
  · simp [Node.holds, hk]

end STLTableau.UnboundedClocked
