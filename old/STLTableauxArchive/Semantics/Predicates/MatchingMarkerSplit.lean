/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Rules.Merging.ResidualMerge
import STLTableauxArchive.Semantics.ResidualJudgementEquivalences
import STLTableaux.Syntax.Judgements

/-! Residual splits that retain an upper predicate with the same stored marker. -/
namespace STLTableau.Judgement
open scoped STL
variable {Clock Var : Type*}

/-- Under residual satisfaction, a predicate in the `↑` form splits into `↑↓`
and `↑` predicates with the same stored left marker. The reset uses a
distinct clock. -/
theorem upper_split_equiv [DecidableEq Clock]
    (c d : Clock) (m : Marker) (kind : TemporalKind)
    (I : BoundedTimeInterval) (φ : Formula Var) (hcd : c ≠ d) :
    (Judgement.predicate (.upper c m kind I φ)) ≡ⱼ
      (⟦d ↦ᶜ 0⟧ ·ⱼ
        ((Judgement.predicate (.bounded c d m (¬ₘ m) kind I φ)) ∧ⱼ
         (Judgement.predicate (.upper d m kind I φ)))) := by
  intro σ P α k
  let β := (⟦d ↦ᶜ 0⟧).apply α
  have hc : β c = α c := ClockResetSet.apply_singleton_of_ne 0 α hcd
  have hd : β d = 0 := ClockResetSet.apply_singleton_self d 0 α
  have hleft : (β d : ℝ) < β c ∨
      ((β d : ℝ) = β c ∧ (m.Includes → m.Includes)) := by
    rw [hd]
    rcases (β c).coe_nonneg.eq_or_lt with h | h
    · exact Or.inr ⟨h, id⟩
    · exact Or.inl h
  have hjoin : (β d : ℝ) < β d ∨
      ((β d : ℝ) = β d ∧ ((¬ₘ m).Includes ∨ m.Includes)) := by
    right
    refine ⟨rfl, ?_⟩
    cases m <;> simp
  change Judgement.Satisfies σ P α k (.predicate (.upper c m kind I φ)) ↔
    Judgement.Satisfies σ P β k
      ((.predicate (.bounded c d m (¬ₘ m) kind I φ)) ∧ⱼ
       (.predicate (.upper d m kind I φ)))
  have hkeep : Judgement.Satisfies σ P α k (.predicate (.upper c m kind I φ)) ↔
      Judgement.Satisfies σ P β k (.predicate (.upper c m kind I φ)) := by
    apply Judgement.satisfies_congr_of_agree
    intro e he
    have hec : e = c := by
      simpa [Judgement.freeClocks, Judgement.predicateClocks] using he
    subst e
    exact hc.symm
  rw [hkeep]
  cases kind with
  | always =>
      exact (Judgement.satisfies_always_merge_iff
        σ P β k c d d m (¬ₘ m) m I φ hleft hjoin).symm
  | eventually =>
      exact (Judgement.satisfies_eventually_merge_iff
        σ P β k c d d m (¬ₘ m) m I φ hleft hjoin).symm

/-- Eventually instance of the split with matching stored markers. -/
theorem upper_eventually_split_equiv [DecidableEq Clock]
    (c d : Clock) (m : Marker) (I : BoundedTimeInterval) (φ : Formula Var)
    (hcd : c ≠ d) :
    ((↑[c,m]◇[I]φ : IntervalPredicate Clock Var) : Judgement Clock Var) ≡ⱼ
      (⟦d ↦ᶜ 0⟧ ·ⱼ
        ((↑↓[c,d,m,¬ₘ m]◇[I]φ : IntervalPredicate Clock Var) ∧ⱼ
         (↑[d,m]◇[I]φ : IntervalPredicate Clock Var))) :=
  upper_split_equiv c d m .eventually I φ hcd

/-- Always instance of the split with matching stored markers. -/
theorem upper_always_split_equiv [DecidableEq Clock]
    (c d : Clock) (m : Marker) (I : BoundedTimeInterval) (φ : Formula Var)
    (hcd : c ≠ d) :
    ((↑[c,m]□[I]φ : IntervalPredicate Clock Var) : Judgement Clock Var) ≡ⱼ
      (⟦d ↦ᶜ 0⟧ ·ⱼ
        ((↑↓[c,d,m,¬ₘ m]□[I]φ : IntervalPredicate Clock Var) ∧ⱼ
         (↑[d,m]□[I]φ : IntervalPredicate Clock Var))) :=
  upper_split_equiv c d m .always I φ hcd

end STLTableau.Judgement
