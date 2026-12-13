/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Closure.ResidualSubsumptionSemantics
import STLTableauxArchive.ModelChecking.Preprocessing.ResidualClosureReadiness
import STLTableaux.Closure.Residual.ClosureSemantics
import STLTableauxArchive.Closure.ResidualAtomicProjection
import STLTableauxArchive.Closure.AlphaClosure

/-! Projection and soundness of closures built from alpha branch representations. -/
namespace STLTableau
open scoped STL
namespace AlphaBranchRepresentation
variable {Clock Var : Type*} [DecidableEq Clock] [Nontrivial Clock]

/-- Closure soundness at a nonterminal interval: under admissibility and the
current invariant, erased current predicates follow by induction on complexity.
The next component is retained in full by `atomicProjection`. -/
theorem closed_satisfies_of_atomicProjection {Φ : TransitionForm Clock Var}
    (hc : expansionRules.IsClosed Φ)
    (hr : ExpansionRules.AllCurrentPredicates Φ IntervalPredicate.TableauReady)
    {σ : FiniteSignal Var} (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P) (hk : k.1 < P.size)
    (hi : Judgement.SetInvariant (P.interval ⟨k.1, hk⟩)
      (Φ.current.resets.apply α) Φ.current.locals)
    (hs : Φ.atomicProjection.Satisfies σ P α k) : Φ.Satisfies σ P α k := by
  classical
  have hpSat : ∀ p : IntervalPredicate Clock Var, Judgement.predicate p ∈ Φ.current.locals →
      Judgement.Satisfies σ P (Φ.current.resets.apply α) k (.predicate p) := by
    intro p
    induction p using (measure IntervalPredicate.complexity).wf.induction with
    | h p ih =>
        intro hp
        by_cases ha : p.IsAtomic
        · exact hs.2.1 (.predicate p) ⟨hp, ha⟩
        · obtain ⟨R, hR⟩ := ConcreteRule.exists_of_ready_not_atomic (hr p hp) ha
          rcases (hc p hp).2 with hn | ⟨S, hS, Ψ, hΨ, B, hB, hsub⟩
          · exact (hn ⟨R, hR⟩).elim
          · have hBSat : B.Satisfies σ P α k := by
              let Q : Judgement Clock Var → Prop := fun J => J ∈ B.current.locals
              have hsmall : (Φ.restrictCurrent Q).Satisfies σ P α k := by
                apply Φ.restrictCurrent_satisfies_of Q TransitionForm.KeepAtomic hs
                intro J hJ hJB
                have hl := Φ.current.locals_are_local J hJ
                cases J with
                | predicate q =>
                    exact ih q (expansionRules.branchTransitionForm_reduced hS hΨ hB hJB) hJ
                | terminal => exact hs.2.1 .terminal ⟨hJ, trivial⟩
                | leftMarker m => exact hs.2.1 (.leftMarker m) ⟨hJ, trivial⟩
                | _ => contradiction
              exact transitionForm_subsumption_sound
                (hsub.restrictCurrent_right Q (fun _ h => h)) hsmall
            exact ConcreteRule.branch_sound hS σ P (Φ.current.resets.apply α) k
              (fun _ => hi p hp) ⟨Ψ, hΨ, (hB.evaluation σ P α k).1.mp hBSat⟩
  refine ⟨hs.1, ?_, hs.2.2⟩
  intro J hJ
  have hl := Φ.current.locals_are_local J hJ
  cases J with
  | predicate p => exact hpSat p hJ
  | terminal => exact hs.2.1 .terminal ⟨hJ, trivial⟩
  | leftMarker m => exact hs.2.1 (.leftMarker m) ⟨hJ, trivial⟩
  | _ => contradiction

theorem closed_atomicProjection_iff {Φ : TransitionForm Clock Var}
    (hc : expansionRules.IsClosed Φ)
    (hr : ExpansionRules.AllCurrentPredicates Φ IntervalPredicate.TableauReady)
    {σ : FiniteSignal Var} (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P) (hk : k.1 < P.size)
    (hi : Judgement.SetInvariant (P.interval ⟨k.1, hk⟩)
      (Φ.current.resets.apply α) Φ.current.locals) :
    Φ.atomicProjection.Satisfies σ P α k ↔ Φ.Satisfies σ P α k :=
  ⟨closed_satisfies_of_atomicProjection hc hr P α k hk hi,
    TransitionForm.atomicProjection_satisfies_of⟩

/-- Soundness of the projected closure follows from the invariant of its
source. The closure invariant is derived using the already-proved expansion path. -/
theorem closure_sound {Φ U : TransitionForm Clock Var}
    (hc : expansionRules.IsClosure Φ U)
    (hr : ExpansionRules.AllCurrentPredicates Φ IntervalPredicate.TableauReady)
    {σ : FiniteSignal Var} (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P) (hk : k.1 < P.size)
    (hi : Φ.InvariantAt P α k hk)
    (hs : U.atomicProjection.Satisfies σ P α k) : Φ.Satisfies σ P α k := by
  have hu := hc.preservesInvariantAt_of_ruleInvariant
    expansionRules_preservesEvaluatedInvariant P α k hk
    (TransitionForm.nonPredicateSatisfies_of_atomicProjection hs) hi
  exact transitionForm_subsumption_sound hc.extension
    (closed_satisfies_of_atomicProjection hc.closed
      (closure_preservesCurrentTableauReady hc hr) P α k hk hu.1 hs)

end AlphaBranchRepresentation
namespace Formula.TableauInput
variable {Clock Var : Type*} [DecidableEq Clock] [Nontrivial Clock]

/-- A projected closure of a certified initial formula is sound with no
caller-supplied invariant: unclocked predicates have the trivial invariant. -/
theorem projected_closure_sound (input : Formula.TableauInput Var)
    {U : TransitionForm Clock Var}
    (hc : AlphaBranchRepresentation.expansionRules.IsClosure input.initialForm U)
    {σ : FiniteSignal Var} (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P) (hk : k.1 < P.size)
    (hs : U.atomicProjection.Satisfies σ P α k) :
    Judgement.Satisfies σ P α k (.predicate (.plain input.1)) := by
  apply (input.initialForm_satisfies σ P α k).1
  apply AlphaBranchRepresentation.closure_sound hc input.initialForm_ready P α k hk ?_ hs
  constructor
  · intro p hp
    have heq : p = .plain input.1 := by
      simpa [initialForm, TransitionForm.ofState, StateForm.ofLocal] using hp
    subst p
    trivial
  · intro hnext N hN
    simp [initialForm, TransitionForm.ofState] at hN

end Formula.TableauInput
end STLTableau
