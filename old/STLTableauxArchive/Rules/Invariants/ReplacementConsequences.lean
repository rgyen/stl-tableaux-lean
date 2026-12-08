/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Rules.Invariants.NumericBranchPreservation
import STLTableauxArchive.Rules.Invariants.SetInvariantProjection

/-! Replacement and agreement lemmas for the judgement-level invariants. -/

namespace STLTableau
open scoped STL
namespace Judgement

theorem nonPredicateSatisfies_congr_of_agree {Clock Var : Type*} {Ψ : Judgement Clock Var}
    {α β : ClockValuation Clock} (h : ∀ c ∈ freeClocks Ψ, α c = β c)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (k : Position P) :
    NonPredicateSatisfies σ P α k Ψ ↔ NonPredicateSatisfies σ P β k Ψ := by
  induction Ψ generalizing α β k with
  | terminal => rfl
  | clock c r a =>
      have hc := h c (by simp [freeClocks])
      simp [NonPredicateSatisfies, hc]
  | leftMarker m => rfl
  | predicate p => rfl
  | next Ψ ih =>
      simp only [NonPredicateSatisfies]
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

/-- A recursively checked branch can replace one judgement in a set while
preserving the direct-member invariant. No reset is applied to the
other members; the branch retains its own evaluation context. -/
theorem setInvariant_replace_of_evaluated {Clock Var : Type*}
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Position P) (hk : k.1 < P.size)
    (L : Set (Judgement Clock Var)) (source B : Judgement Clock Var)
    (hL : SetInvariant (P.interval ⟨k.1, hk⟩) α L)
    (hB : EvaluatedInvariant σ P α k B) :
    SetInvariant (P.interval ⟨k.1, hk⟩) α (insert B (L \ {source})) := by
  intro p hp
  rcases Set.mem_insert_iff.1 hp with heq | hp
  · subst B
    simpa only [EvaluatedInvariant, dif_pos hk] using hB
  · exact hL p hp.1

/-- Flatten only the outer conjunctions of a branch. Next/reset bodies
remain intact so their time and clock evaluation contexts are preserved.
The result is a set of judgement conjuncts. -/
def conjuncts {Clock Var : Type*} : Judgement Clock Var → Set (Judgement Clock Var)
  | .conj Φ Ψ => conjuncts Φ ∪ conjuncts Ψ
  | Ψ => {Ψ}

/-- Replacing outer conjunctions by a set preserves satisfaction. -/
theorem satisfies_conjuncts_iff {Clock Var : Type*}
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Position P) (B : Judgement Clock Var) :
    (∀ Ψ ∈ conjuncts B, (σ,P,α,k)⊨ⱼΨ) ↔ (σ,P,α,k)⊨ⱼB := by
  induction B with
  | conj Φ Ψ ihΦ ihΨ =>
      simpa only [conjuncts, Set.mem_union, or_imp, forall_and, Satisfies] using
        and_congr ihΦ ihΨ
  | _ => simp only [conjuncts, Set.mem_singleton_iff, forall_eq]

/-- Flattening preserves recursive invariant obligations as well. -/
theorem evaluatedInvariant_conjuncts_iff {Clock Var : Type*}
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Position P) (B : Judgement Clock Var) :
    (∀ Ψ ∈ conjuncts B, EvaluatedInvariant σ P α k Ψ) ↔
      EvaluatedInvariant σ P α k B := by
  induction B with
  | conj Φ Ψ ihΦ ihΨ =>
      simpa only [conjuncts, Set.mem_union, or_imp, forall_and, EvaluatedInvariant] using
        and_congr ihΦ ihΨ
  | _ => simp only [conjuncts, Set.mem_singleton_iff, forall_eq]

/-- Replace one set member with all outer conjuncts of a checked branch.
The unchanged context retains its clocks and direct-member invariant. -/
theorem setInvariant_replace_conjuncts_of_evaluated {Clock Var : Type*}
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Position P) (hk : k.1 < P.size)
    (L : Set (Judgement Clock Var)) (source B : Judgement Clock Var)
    (hL : SetInvariant (P.interval ⟨k.1, hk⟩) α L)
    (hB : EvaluatedInvariant σ P α k B) :
    SetInvariant (P.interval ⟨k.1, hk⟩) α ((L \ {source}) ∪ conjuncts B) := by
  apply (setInvariant_union _ _ _ _).2
  constructor
  · intro p hp
    exact hL p hp.1
  · exact setInvariant_of_evaluated σ P α k hk (conjuncts B)
      ((evaluatedInvariant_conjuncts_iff σ P α k B).2 hB)

end Judgement
end STLTableau

namespace STLTableau.Section3
open scoped STL
variable {Clock Var : Type*}
namespace TransitionForm

theorem underReset_nonPredicate (F : TransitionForm Clock Var) (Λ : ClockResetSet Clock)
    (hg : F.current.guards = ∅) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    (F.underReset Λ).nonPredicateHolds σ P α k ↔ F.nonPredicateHolds σ P (Λ.apply α) k := by
  simp only [underReset,nonPredicateHolds,StateForm.nonPredicateHolds,hg,Set.mem_empty_iff_false,
    IsEmpty.forall_iff,implies_true,true_and,ClockResetSet.apply_union_eq_comp]

end TransitionForm
end STLTableau.Section3
