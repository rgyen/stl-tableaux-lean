/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Correctness.JudgementTableauSoundness
import STLTableaux.Finiteness.Derivation.CompletedFreeClocks
import STLTableaux.Finiteness.Derivation.ResetTrimming
import STLTableaux.Closure.Correctness.RawClosureSoundness
import STLTableaux.Closure.Support.RawClosureFreeSupport

/-! The same completed reduction trees, with literal raw original closures.
No alpha-enabled admission case is included. -/
namespace STLTableau.Section4.Finiteness.RawCompletedDerivation
open Section3 ResetTrimming
open CompletedDerivation (Tree)
variable {Clock Var : Type*}
inductive Member [DecidableEq Clock] :
    Section3.StateForm Clock Var → Section3.TransitionForm Clock Var → Prop
  | original {N : Section3.StateForm Clock Var} {F : Section3.TransitionForm Clock Var} :
      ConcreteMixed.catalogue.IsClosure (.ofState N) F →
      N.Ready → Member N F
  | completed {N : Section3.StateForm Clock Var} {F : Section3.TransitionForm Clock Var}
      {J H A} : Tree J H A →
      SafeNormalization J (.ofState N) → SafeNormalization H F →
      SafeNormalization A F.atomicProjection → Member N F

private theorem atomicProjection_nonPredicate_iff (F : Section3.TransitionForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    F.atomicProjection.nonPredicateHolds σ P α k ↔ F.nonPredicateHolds σ P α k := by
  constructor
  · intro h
    refine ⟨⟨h.1.1, ?_⟩, h.2⟩
    intro l hl
    cases l with
    | terminal => exact h.1.2 .terminal ⟨hl,trivial⟩
    | marker m => exact h.1.2 (.marker m) ⟨hl,trivial⟩
    | predicate p => trivial
  · intro h
    exact ⟨⟨h.1.1, fun l hl => h.1.2 l hl.1⟩, h.2⟩


theorem member_localLaws [DecidableEq Clock] [Nontrivial Clock] :
    JudgementTableau.LocalLaws (Member (Clock := Clock) (Var := Var)) := by
  constructor
  · intro N F h σ P α k hs
    cases h with
    | original hc hr => exact (hc.extension.nonPredicateHolds σ P α k hs).1
    | completed D hJ hH hA =>
      have ha := (hA.nonPredicate σ P α k).1 ((atomicProjection_nonPredicate_iff F σ P α k).2 hs)
      exact ((hJ.nonPredicate σ P α k).2 (D.nonPredicate_recover σ P α k ha).1).1
  · intro N F h σ P α k hi hs
    have hin : (Section3.TransitionForm.ofState N).EvaluatedNumeric σ P α k :=
      ⟨hi,by intro M hm; cases hm⟩
    cases h with
    | original hc hr => exact ConcreteMixed.minimal_closure_numeric hc σ P α k hin hs
    | completed D hJ hH hA =>
      have ha := (hA.nonPredicate σ P α k).1 ((atomicProjection_nonPredicate_iff F σ P α k).2 hs)
      exact (hH.numeric σ P α k).2
        (D.numeric_occurrences_and_outputs σ P α k ((hJ.numeric σ P α k).1 hin) ha).2.1
  · intro N F h σ P α k hi hs
    have hin : (Section3.TransitionForm.ofState N).EvaluatedNumeric σ P α k :=
      ⟨hi,by intro M hm; cases hm⟩
    cases h with
    | original hc hr =>
      have hready := ConcreteMixed.closure_ready hc
        ((Section3.TransitionForm.ready_ofState N).2 hr)
      have hf := ConcreteMixed.minimal_closure_holds_of_atomicProjection hc
        (fun p hp => (hready.1 (.predicate p) hp).admitted) σ P α k hin hs
      exact ⟨hf,(hc.extension.sound σ P α k hf).1⟩
    | completed D hJ hH hA =>
      have hh := D.recover_from_input_numeric σ P α k ((hJ.numeric σ P α k).1 hin)
        ((hA.holds σ P α k).1 hs)
      exact ⟨(hH.holds σ P α k).2 hh.2, ((hJ.holds σ P α k).2 hh.1).1⟩

inductive Admitted [DecidableEq Clock] :
    Section3.StateForm Clock Var → Section3.TransitionForm Clock Var → Prop
  | original {M F} : ConcreteMixed.catalogue.IsClosure (.ofState M) F →
      M.Ready → Admitted M F
  | replayed {M F M₀ F₀} : trimState M₀ = trimState M →
      Member M₀ F₀ → trim F₀ = F → Admitted M F

theorem admitted_trim [DecidableEq Clock]
    {M : Section3.StateForm Clock Var} {F : Section3.TransitionForm Clock Var}
    (h : Member M F) : Admitted (trimState M) (trim F) :=
  .replayed (CompletedDerivation.trimState_idempotent M).symm h rfl


private theorem state_nonPredicate_of_trim_eq {N M : Section3.StateForm Clock Var}
    (he : trimState N = trimState M) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    N.nonPredicateHolds σ P α k ↔ M.nonPredicateHolds σ P α k := by
  rw [← trimState_nonPredicateHolds N σ P α k, he, trimState_nonPredicateHolds]

private theorem state_numeric_of_trim_eq {N M : Section3.StateForm Clock Var}
    (he : trimState N = trimState M) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    N.EvaluatedNumeric σ P α k ↔ M.EvaluatedNumeric σ P α k := by
  rw [← trimState_numeric N σ P α k, he, trimState_numeric]

private theorem state_holds_of_trim_eq {N M : Section3.StateForm Clock Var}
    (he : trimState N = trimState M) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    N.holds σ P α k ↔ M.holds σ P α k := by
  rw [← trimState_holds N σ P α k, he, trimState_holds]


theorem admitted_localLaws [DecidableEq Clock] [Nontrivial Clock] :
    JudgementTableau.LocalLaws (Admitted (Clock := Clock) (Var := Var)) := by
  constructor
  · intro M F h σ P α k hs
    cases h with
    | original hc hr =>
      exact member_localLaws.nonPredicate (.original hc hr) σ P α k hs
    | replayed he hm ht =>
      subst F
      exact (state_nonPredicate_of_trim_eq he σ P α k).1
        (member_localLaws.nonPredicate hm σ P α k ((trim_nonPredicateHolds _ σ P α k).1 hs))
  · intro M F h σ P α k hi hs
    cases h with
    | original hc hr =>
      exact member_localLaws.numeric (.original hc hr) σ P α k hi hs
    | replayed he hm ht =>
      subst F
      exact (trim_numeric _ σ P α k).2
        (member_localLaws.numeric hm σ P α k ((state_numeric_of_trim_eq he σ P α k).2 hi)
          ((trim_nonPredicateHolds _ σ P α k).1 hs))
  · intro M F h σ P α k hi hs
    cases h with
    | original hc hr =>
      exact member_localLaws.recover (.original hc hr) σ P α k hi hs
    | replayed he hm ht =>
      subst F
      obtain ⟨hf, hn⟩ := member_localLaws.recover hm σ P α k
        ((state_numeric_of_trim_eq he σ P α k).2 hi)
        ((trim_atomicProjection_holds _ σ P α k).1 hs)
      exact ⟨(trim_holds _ σ P α k).2 hf, (state_holds_of_trim_eq he σ P α k).1 hn⟩

variable [DecidableEq Clock]

theorem Member.free_subset {N : Section3.StateForm Clock Var}
    {F : Section3.TransitionForm Clock Var}
    (h : Member N F) : F.freeClocks ⊆ N.freeClocks := by
  have hs : F.freeClocks ⊆ (Section3.TransitionForm.ofState N).freeClocks := by
    cases h with
    | original hc _ => exact RawClosure.closure_free_subset hc
    | completed D hJ hH _ => rw [hH.freeClocks_eq, hJ.freeClocks_eq]; exact D.free_subset
  simpa only [Section3.TransitionForm.ofState, Section3.TransitionForm.freeClocks,
    Section3.TransitionForm.bodyFreeClocks, Set.union_empty, Section3.StateForm.freeClocks] using hs

/-- Replaying and trimming unused resets preserves the same free-clock bound. -/
theorem Admitted.free_subset {N : Section3.StateForm Clock Var}
    {F : Section3.TransitionForm Clock Var} (h : Admitted N F) :
    F.freeClocks ⊆ N.freeClocks := by
  cases h with
  | original hc hr => exact (Member.original hc hr).free_subset
  | replayed he hm ht =>
    rw [← ht]
    have hfree := congrArg Section3.StateForm.freeClocks he
    simp only [trimState_freeClocks] at hfree
    simpa only [trim_freeClocks, hfree] using hm.free_subset

end STLTableau.Section4.Finiteness.RawCompletedDerivation
