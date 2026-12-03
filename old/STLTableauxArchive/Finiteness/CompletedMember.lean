/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Closure.Correctness.FaithfulClosureSoundness
import STLTableauxArchive.Syntax.ContextualReadiness
import STLTableauxArchive.Closure.ContextualClosureFreeSupport
import STLTableaux.Finiteness.Correctness.JudgementTableauSoundness
import STLTableaux.Finiteness.Derivation.CompletedFreeClocks

/-! Contextual closure membership for completed derivation trees. -/
namespace STLTableau.Section4.Finiteness.CompletedDerivation

open Section3
open scoped STL
variable {Clock Var : Type*}

inductive Member [DecidableEq Clock] :
    Section3.StateForm Clock Var → Section3.TransitionForm Clock Var → Prop
  | original {N : Section3.StateForm Clock Var} {F : Section3.TransitionForm Clock Var} :
      ConcreteContextual.catalogue.IsClosure (.ofState N) F →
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
    | original hc hr => exact ConcreteContextual.minimal_closure_numeric hc σ P α k hin hs
    | completed D hJ hH hA =>
      have ha := (hA.nonPredicate σ P α k).1 ((atomicProjection_nonPredicate_iff F σ P α k).2 hs)
      exact (hH.numeric σ P α k).2
        (D.numeric_occurrences_and_outputs σ P α k ((hJ.numeric σ P α k).1 hin) ha).2.1
  · intro N F h σ P α k hi hs
    have hin : (Section3.TransitionForm.ofState N).EvaluatedNumeric σ P α k :=
      ⟨hi,by intro M hm; cases hm⟩
    cases h with
    | original hc hr =>
      have hready := ConcreteContextual.closure_ready hc
        ((Section3.TransitionForm.ready_ofState N).2 hr)
      have hf := ConcreteContextual.minimal_closure_holds_of_atomicProjection hc
        (fun p hp => (hready.1 (.predicate p) hp).admitted) σ P α k hin hs
      exact ⟨hf,(hc.extension.sound σ P α k hf).1⟩
    | completed D hJ hH hA =>
      have hh := D.recover_from_input_numeric σ P α k ((hJ.numeric σ P α k).1 hin)
        ((hA.holds σ P α k).1 hs)
      exact ⟨(hH.holds σ P α k).2 hh.2, ((hJ.holds σ P α k).2 hh.1).1⟩

variable [DecidableEq Clock]

/-- A full C(M) output cannot read any fresh free name. -/
theorem Member.free_subset {N : Section3.StateForm Clock Var}
    {F : Section3.TransitionForm Clock Var}
    (h : Member N F) : F.freeClocks ⊆ N.freeClocks := by
  have hs : F.freeClocks ⊆ (Section3.TransitionForm.ofState N).freeClocks := by
    cases h with
    | original hc _ => exact ConcreteContextual.closure_freeClocks_subset hc
    | completed D hJ hH _ => rw [hH.freeClocks_eq, hJ.freeClocks_eq]; exact D.free_subset
  simpa only [Section3.TransitionForm.ofState, Section3.TransitionForm.freeClocks,
    Section3.TransitionForm.bodyFreeClocks, Set.union_empty, Section3.StateForm.freeClocks] using hs

run_elab do
  for ax in ← Lean.collectAxioms ``member_localLaws do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "closure calculus: unexpected axiom {ax}"

end STLTableau.Section4.Finiteness.CompletedDerivation
