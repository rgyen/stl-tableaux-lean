/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Rules.Catalogue.ConcreteRule
import STLTableauxArchive.Closure.Residual.Closure

/-! Residual transition-form representatives for concrete expansion rules. -/
namespace STLTableau

open scoped STL

namespace StateForm

/-- Empty state form, used as the neutral current component of a normalized
`next` judgement. -/
def empty {Clock Var : Type*} : StateForm Clock Var where
  constraints := ∅
  constraints_finite := Set.finite_empty
  resets := ClockResetSet.empty
  locals := ∅
  locals_finite := Set.finite_empty
  locals_are_local := by simp

/-- State form containing one local judgement. -/
def ofLocal {Clock Var : Type*} (J : Judgement Clock Var) (hJ : J.IsLocal) :
    StateForm Clock Var where
  constraints := ∅
  constraints_finite := Set.finite_empty
  resets := ClockResetSet.empty
  locals := {J}
  locals_finite := Set.finite_singleton J
  locals_are_local := by simpa

/-- State form containing one clock constraint. -/
def ofClock {Clock Var : Type*} (c : Clock) (r : ClockRelation) (a : NNReal) :
    StateForm Clock Var where
  constraints := {⟨c, r, a⟩}
  constraints_finite := Set.finite_singleton _
  resets := ClockResetSet.empty
  locals := ∅
  locals_finite := Set.finite_empty
  locals_are_local := by simp

@[simp] theorem satisfies_empty {Clock Var : Type*}
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P) :
    (empty : StateForm Clock Var).Satisfies σ P α k := by
  simp [empty, StateForm.Satisfies]

@[simp] theorem satisfies_ofLocal {Clock Var : Type*}
    (J : Judgement Clock Var) (hJ : J.IsLocal)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P) :
    (ofLocal J hJ).Satisfies σ P α k ↔ Judgement.Satisfies σ P α k J := by
  simp [ofLocal, StateForm.Satisfies]

@[simp] theorem satisfies_ofClock {Clock Var : Type*}
    (c : Clock) (r : ClockRelation) (a : NNReal)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P) :
    (ofClock c r a : StateForm Clock Var).Satisfies σ P α k ↔
      Judgement.Satisfies σ P α k (.clock c r a) := by
  simp [ofClock, StateForm.Satisfies, ClockConstraint.Satisfies,
    Judgement.Satisfies]

end StateForm

namespace TransitionForm

/-- Transition form consisting only of a next state. -/
def ofNextState {Clock Var : Type*} (S : StateForm Clock Var) :
    TransitionForm Clock Var :=
  { current := StateForm.empty, nextPart := some S }

/-- Add a reset surrounding an already normalized transition form. The reset is
placed before the form's existing current resets, matching nested reset
evaluation. Semantic correctness later requires their consistency. -/
def prependReset {Clock Var : Type*} (Λ : ClockResetSet Clock)
    (Φ : TransitionForm Clock Var) : TransitionForm Clock Var :=
  { current :=
      { constraints := Φ.current.constraints
        constraints_finite := Φ.current.constraints_finite
        resets := Λ.union Φ.current.resets
        locals := Φ.current.locals
        locals_finite := Φ.current.locals_finite
        locals_are_local := Φ.current.locals_are_local }
    nextPart := Φ.nextPart }

@[simp] theorem nextPart_prependReset {Clock Var : Type*}
    (Λ : ClockResetSet Clock) (Φ : TransitionForm Clock Var) :
    (prependReset Λ Φ).nextPart = Φ.nextPart := rfl

@[simp] theorem current_prependReset {Clock Var : Type*}
    (Λ : ClockResetSet Clock) (Φ : TransitionForm Clock Var) :
    (prependReset Λ Φ).current.resets = Λ.union Φ.current.resets := rfl

/-- Structural transition-form transition-form normalization for the judgement grammar. It returns
`none` exactly when a nested `next` prevents the result from having the
single optional-next shape. Reset consistency and alpha-renaming are
separate correctness obligations of `BranchTransitionForms`. -/
def toTransitionForm? {Clock Var : Type*} :
    Judgement Clock Var → Option (TransitionForm Clock Var)
  | .terminal => some (ofState (StateForm.ofLocal .terminal trivial))
  | .clock c r a => some (ofState (StateForm.ofClock c r a))
  | .leftMarker m => some (ofState (StateForm.ofLocal (.leftMarker m) trivial))
  | .predicate p => some (ofState (StateForm.ofLocal (.predicate p) trivial))
  | .reset Λ Ψ => (toTransitionForm? Ψ).map (prependReset Λ)
  | .conj Ψ₁ Ψ₂ => do
      let Φ₁ ← toTransitionForm? Ψ₁
      let Φ₂ ← toTransitionForm? Ψ₂
      pure (Φ₁.union Φ₂)
  | .next Ψ => do
      let Φ ← toTransitionForm? Ψ
      match Φ.nextPart with
      | none => pure (ofNextState Φ.current)
      | some _ => none

@[simp] theorem toTransitionForm_terminal {Clock Var : Type*} :
    toTransitionForm? (.terminal : Judgement Clock Var) =
      some (ofState (StateForm.ofLocal .terminal trivial)) := rfl

@[simp] theorem toTransitionForm_clock {Clock Var : Type*}
    (c : Clock) (r : ClockRelation) (a : NNReal) :
    toTransitionForm? (.clock c r a : Judgement Clock Var) =
      some (ofState (StateForm.ofClock c r a)) := rfl

@[simp] theorem toTransitionForm_leftMarker {Clock Var : Type*} (m : Marker) :
    toTransitionForm? (.leftMarker m : Judgement Clock Var) =
      some (ofState (StateForm.ofLocal (.leftMarker m) trivial)) := rfl

@[simp] theorem toTransitionForm_predicate {Clock Var : Type*}
    (p : IntervalPredicate Clock Var) :
    toTransitionForm? (.predicate p) =
      some (ofState (StateForm.ofLocal (.predicate p) trivial)) := rfl

@[simp] theorem toTransitionForm_reset {Clock Var : Type*} (Λ : ClockResetSet Clock)
    (Ψ : Judgement Clock Var) :
    toTransitionForm? (.reset Λ Ψ) = (toTransitionForm? Ψ).map (prependReset Λ) := rfl

@[simp] theorem toTransitionForm_conj {Clock Var : Type*} (Ψ₁ Ψ₂ : Judgement Clock Var) :
    toTransitionForm? (.conj Ψ₁ Ψ₂) = (do
      let Φ₁ ← toTransitionForm? Ψ₁
      let Φ₂ ← toTransitionForm? Ψ₂
      pure (Φ₁.union Φ₂)) := rfl

end TransitionForm

/-- The properties of branch transition forms used in `app:expansion-branch-clocks`.
`relation Λ Ψ B` means that `B` represents `Λ.Ψ` in transition form.
The structural operation `toTransitionForm?` alone does not establish these
properties: reset scope, free clocks, and alpha-conversion still require proofs. -/
structure BranchTransitionForms (Clock Var : Type*) where
  relation : ClockResetSet Clock → Judgement Clock Var →
    TransitionForm Clock Var → Prop
  mono : ∀ {Λ₁ Λ₂ Ψ B}, Λ₁.Subset Λ₂ →
    Disjoint (Λ₂.clocks \ Λ₁.clocks) (Ψ.freeClocks \ Λ₁.clocks) →
    relation Λ₁ Ψ B → relation Λ₂ Ψ B
  currentPredicate_mem : ∀ {Λ Ψ B q}, relation Λ Ψ B →
    Judgement.predicate q ∈ B.current.locals → q ∈ Ψ.currentPredicates
  satisfies_iff : ∀ {Ψ Λ B}, relation Λ Ψ B →
    ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
      (α : ClockValuation Clock) (k : Judgement.Position P),
      B.Satisfies σ P α k ↔ Judgement.Satisfies σ P (Λ.apply α) k Ψ
  nonPredicateSatisfies_iff : ∀ {Ψ Λ B}, relation Λ Ψ B →
    ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
      (α : ClockValuation Clock) (k : Judgement.Position P),
      B.NonPredicateSatisfies σ P α k ↔ Judgement.NonPredicateSatisfies σ P (Λ.apply α) k Ψ
  currentInvariant : ∀ {Ψ Λ B}, relation Λ Ψ B →
    ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
      (α : ClockValuation Clock) (k : Judgement.Position P)
      (hk : k.1 < P.size),
      Judgement.EvaluatedInvariant σ P (Λ.apply α) k Ψ →
      Judgement.SetInvariant (P.interval ⟨k.1, hk⟩)
        (B.current.resets.apply α) B.current.locals
  nextInvariant : ∀ {Ψ Λ B}, relation Λ Ψ B →
    ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
      (α : ClockValuation Clock) (k : Judgement.Position P)
      (hnext : k.1 + 1 < P.size) (N : StateForm Clock Var),
      B.nextPart = some N →
      Judgement.EvaluatedInvariant σ P (Λ.apply α) k Ψ →
      Judgement.SetInvariant (P.interval ⟨k.1 + 1, hnext⟩)
        (N.resets.apply (ClockResetSet.elapse (B.current.resets.apply α)
          (Judgement.duration P ⟨k.1, by omega⟩))) N.locals

namespace ConcreteRule

variable {Clock Var : Type*} [DecidableEq Clock]

/-- A branch has no free clocks other than those of its source predicate;
clocks introduced by a rule are reset-bound. -/
theorem branchFreeClocks
    {p : IntervalPredicate Clock Var} {R : ExpansionRule Clock Var}
    (hrule : ConcreteRule p R) {B : Judgement Clock Var}
    (hB : B ∈ R.branches) : B.freeClocks ⊆ p.clockSet := by
  classical
  cases hrule <;>
    simp only [ExpansionRule.plainAnd, ExpansionRule.plainOr,
      ExpansionRule.plainUntil, ExpansionRule.plainRelease,
      ExpansionRule.openEventually, ExpansionRule.openAlways,
      ExpansionRule.upperAlways, ExpansionRule.boundedAlways,
      ExpansionRule.upperEventually, ExpansionRule.boundedEventually,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at hB <;>
    (try split_ifs at hB) <;>
    (try simp only [List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hB) <;>
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ExpansionRule.upperAlways_defer, ExpansionRule.upperAlways_check,
      ExpansionRule.boundedAlways_defer, ExpansionRule.boundedAlways_check,
      ExpansionRule.boundedAlways_finish, ExpansionRule.upperEventually_defer,
      ExpansionRule.upperEventually_check, ExpansionRule.boundedEventually_defer,
      ExpansionRule.boundedEventually_check, ExpansionRule.boundedEventually_finish,
      Judgement.freeClocks, Judgement.predicateClocks, IntervalPredicate.clockSet,
      ClockResetSet.clocks_union, Judgement.markedLT, Judgement.markedGT] <;>
    (try split) <;> simp_all [Judgement.freeClocks,
      Set.subset_def] <;> aesop

end ConcreteRule

namespace BranchTransitionForms

variable {Clock Var : Type*} [DecidableEq Clock]

/-- Assemble the expansion rules from an implementation of
the alpha-converting transition-form representation interface. -/
def expansionRules (A : BranchTransitionForms Clock Var) : ExpansionRules Clock Var where
  rule := ConcreteRule
  branchTransitionForm := A.relation
  branchTransitionForm_mono := A.mono
  branchFreeClocks := by
    intro p R Ψ hR hΨ
    exact ConcreteRule.branchFreeClocks hR hΨ
  branchTransitionForm_reduced := by
    intro p R Ψ Λ B q hR hΨ hB hq
    have hlt := ConcreteRule.complexityReduced hR Ψ hΨ q
      (A.currentPredicate_mem hB hq)
    simpa [ConcreteRule.source_eq hR] using hlt
  branchTransitionForm_satisfies_iff := A.satisfies_iff
  branchTransitionForm_nonPredicateSatisfies_iff := A.nonPredicateSatisfies_iff
  branchTransitionForm_currentInvariant := A.currentInvariant
  branchTransitionForm_nextInvariant := A.nextInvariant

@[simp] theorem expansionRules_rule_iff (A : BranchTransitionForms Clock Var)
    (p : IntervalPredicate Clock Var) (R : ExpansionRule Clock Var) :
    (A.expansionRules.rule p R ↔ ConcreteRule p R) := Iff.rfl

end BranchTransitionForms

end STLTableau
