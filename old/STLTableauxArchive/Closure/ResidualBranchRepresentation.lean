/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Semantics.ResidualJudgementEquivalences
import STLTableauxArchive.Closure.ResidualSubsumptionSemantics
import STLTableauxArchive.Closure.ResidualBranchEvaluation
import STLTableauxArchive.Closure.ResidualRuleInvariant
import STLTableauxArchive.Rules.Invariants.ReplacementConsequences
import STLTableauxArchive.Rules.Invariants.SetInvariantProjection

/-! Structural representatives of residual catalogue branches and their invariant laws. -/
namespace STLTableau
open scoped STL

variable {Clock Var : Type*} in
/-- Extra resets disjoint from a branch's unbound free clocks preserve its
valuation. This is the reset-agreement step used in rule-closure monotonicity. -/
theorem ClockResetSet.apply_agree_of_fresh_extension
    {Λ₁ Λ₂ : ClockResetSet Clock} {Ψ : Judgement Clock Var}
    (hsub : Λ₁.Subset Λ₂)
    (hfresh : Disjoint (Λ₂.clocks \ Λ₁.clocks) (Ψ.freeClocks \ Λ₁.clocks))
    (α : ClockValuation Clock) :
    ∀ c ∈ Ψ.freeClocks, Λ₁.apply α c = Λ₂.apply α c := by
  intro c hc
  symm
  apply ClockResetSet.apply_eq_of_subset_of_not_extra hsub α
  intro hextra
  exact Set.disjoint_left.1 hfresh hextra ⟨hc, hextra.2⟩

variable {Clock Var : Type*} in
/-- The branch and its non-predicate part both retain their meaning under
an irrelevant extension of the enclosing reset set. -/
theorem Judgement.equivalent_of_fresh_reset_extension
    {Λ₁ Λ₂ : ClockResetSet Clock} {Ψ : Judgement Clock Var}
    (hsub : Λ₁.Subset Λ₂)
    (hfresh : Disjoint (Λ₂.clocks \ Λ₁.clocks) (Ψ.freeClocks \ Λ₁.clocks))
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P) :
    (Judgement.Satisfies σ P (Λ₁.apply α) k Ψ ↔
      Judgement.Satisfies σ P (Λ₂.apply α) k Ψ) ∧
    (Judgement.NonPredicateSatisfies σ P (Λ₁.apply α) k Ψ ↔
      Judgement.NonPredicateSatisfies σ P (Λ₂.apply α) k Ψ) := by
  have h := ClockResetSet.apply_agree_of_fresh_extension hsub hfresh α
  exact ⟨Judgement.satisfies_congr_of_agree h σ P k,
    Judgement.nonPredicateSatisfies_congr_of_agree h σ P k⟩

namespace TransitionForm

/-- Normalization only rearranges current predicate occurrences. -/
theorem toTransitionForm_currentPredicates {Clock Var : Type*}
    (Ψ : Judgement Clock Var) {Φ : TransitionForm Clock Var}
    (h : toTransitionForm? Ψ = some Φ) (q : IntervalPredicate Clock Var) :
    .predicate q ∈ Φ.current.locals ↔ q ∈ Ψ.currentPredicates := by
  induction Ψ generalizing Φ with
  | terminal => cases h; simp [ofState, StateForm.ofLocal, Judgement.currentPredicates]
  | clock c r a => cases h; simp [ofState, StateForm.ofClock, Judgement.currentPredicates]
  | leftMarker m => cases h; simp [ofState, StateForm.ofLocal, Judgement.currentPredicates]
  | predicate p => cases h; simp [ofState, StateForm.ofLocal, Judgement.currentPredicates]
  | reset Λ Ψ ih =>
      cases he : toTransitionForm? Ψ with
      | none => simp [toTransitionForm?, he] at h
      | some F =>
          simp only [toTransitionForm?, he, Option.map_some, Option.some.injEq] at h
          subst Φ
          simpa only [prependReset, Judgement.currentPredicates] using ih he
  | conj Ψ Χ ihΨ ihΧ =>
      cases he : toTransitionForm? Ψ with
      | none => simp [toTransitionForm?, he] at h
      | some F =>
          cases hf : toTransitionForm? Χ with
          | none => simp [toTransitionForm?, he, hf] at h
          | some G =>
              simp [toTransitionForm?, he, hf] at h
              subst Φ
              simpa only [union, StateForm.union, Set.mem_union,
                Judgement.currentPredicates] using or_congr (ihΨ he) (ihΧ hf)
  | next Ψ ih =>
      cases he : toTransitionForm? Ψ with
      | none => simp [toTransitionForm?, he] at h
      | some F =>
          cases hn : F.nextPart with
          | some N => simp [toTransitionForm?, he, hn] at h
          | none =>
              simp [toTransitionForm?, he, hn] at h
              subst Φ
              simp [ofNextState, StateForm.empty, Judgement.currentPredicates]

end TransitionForm

namespace ConcreteRule
variable {Clock Var : Type*} [DecidableEq Clock]

/-- Every branch of every registered expansion rule has a transition
form, as asserted after the successive-expansion construction in the manuscript. -/
theorem branch_has_transitionForm
    {p : IntervalPredicate Clock Var} {R : ExpansionRule Clock Var}
    (hrule : ConcreteRule p R) {B : Judgement Clock Var}
    (hB : B ∈ R.branches) : ∃ Φ, TransitionForm.toTransitionForm? B = some Φ := by
  cases hrule with
  | plainAnd => simp_all [ExpansionRule.plainAnd, TransitionForm.toTransitionForm?]
  | plainOr =>
      simp only [ExpansionRule.plainOr, List.mem_cons, List.not_mem_nil,
        or_false] at hB
      rcases hB with rfl | rfl <;> simp [TransitionForm.toTransitionForm?]
  | plainUntil =>
      simp only [ExpansionRule.plainUntil, List.mem_cons, List.not_mem_nil,
        or_false] at hB
      rcases hB with rfl | rfl <;> simp [TransitionForm.toTransitionForm?, TransitionForm.ofState]
  | plainRelease =>
      simp only [ExpansionRule.plainRelease, List.mem_cons, List.not_mem_nil,
        or_false] at hB
      rcases hB with rfl | rfl | rfl <;>
        simp [TransitionForm.toTransitionForm?, TransitionForm.ofState]
  | openEventually =>
      simp only [ExpansionRule.openEventually, List.mem_cons, List.not_mem_nil,
        or_false] at hB
      rcases hB with rfl | rfl <;> simp [TransitionForm.toTransitionForm?]
  | openAlways =>
      simp only [ExpansionRule.openAlways, List.mem_cons, List.not_mem_nil,
        or_false] at hB
      rcases hB with rfl | rfl <;> simp [TransitionForm.toTransitionForm?]
  | upperAlways c d b I φ hcd =>
      simp only [ExpansionRule.upperAlways, List.mem_cons, List.not_mem_nil,
        or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases b <;>
        simp [ExpansionRule.upperAlways_defer, ExpansionRule.upperAlways_check,
          Judgement.markedLT, Judgement.markedGT, TransitionForm.toTransitionForm?,
          Marker.imp, Marker.conj, Marker.complement,
          TransitionForm.unionNext, TransitionForm.ofState]
  | boundedAlways c d b q I φ hcd =>
      simp only [ExpansionRule.boundedAlways, List.mem_cons, List.not_mem_nil,
        or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases b <;> cases q <;>
        simp [ExpansionRule.boundedAlways_defer, ExpansionRule.boundedAlways_check,
          ExpansionRule.boundedAlways_finish, TransitionForm.toTransitionForm?,
          Judgement.markedLT, Judgement.markedGT, TransitionForm.unionNext,
          Marker.imp, Marker.conj, Marker.notConj, Marker.complement,
          TransitionForm.ofState]
  | upperEventually c d b I φ hcd =>
      classical
      by_cases hz : I.lower = 0
      · simp only [ExpansionRule.upperEventually, hz, if_pos, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with hdefer | hplain
        · rcases hdefer with rfl | rfl <;> cases b <;>
            simp [ExpansionRule.upperEventually_defer, Judgement.markedLT,
              Marker.imp, Marker.complement, TransitionForm.toTransitionForm?,
              TransitionForm.unionNext, TransitionForm.ofState]
        · subst B
          simp [TransitionForm.toTransitionForm?]
      · simp only [ExpansionRule.upperEventually, hz, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with hdefer | hcheck
        · rcases hdefer with rfl | rfl <;> cases b <;>
            simp [ExpansionRule.upperEventually_defer, Judgement.markedLT,
              Marker.imp, Marker.complement, TransitionForm.toTransitionForm?,
              TransitionForm.unionNext, TransitionForm.ofState]
        · have hcheck' : B = ExpansionRule.upperEventually_check c d b ○ I φ ∨
              B = ExpansionRule.upperEventually_check c d b ● I φ := by
            simpa only [if_false, List.mem_cons, List.not_mem_nil, or_false] using hcheck
          rcases hcheck' with rfl | rfl <;> cases b <;>
            simp [ExpansionRule.upperEventually_check, Judgement.markedGT,
              Marker.conj, Marker.complement, TransitionForm.toTransitionForm?,
              TransitionForm.unionNext, TransitionForm.ofState]
  | boundedEventually c d b q I φ hcd =>
      simp only [ExpansionRule.boundedEventually, List.mem_cons, List.not_mem_nil,
        or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases b <;> cases q <;>
        simp [ExpansionRule.boundedEventually_defer,
          ExpansionRule.boundedEventually_check,
          ExpansionRule.boundedEventually_finish, TransitionForm.toTransitionForm?,
          Judgement.markedLT, Judgement.markedGT, TransitionForm.unionNext,
          Marker.imp, Marker.conj, Marker.notConj, Marker.complement,
          TransitionForm.ofState]

end ConcreteRule

namespace ConcreteRule
variable {Clock Var : Type*} [DecidableEq Clock]

set_option maxHeartbeats 12000000 in
-- Enumerating all ten rule families checks three evaluation relations per branch.
set_option linter.unusedSimpArgs false in
/-- Each expansion branch normalizes under the enclosing resets, preserving
satisfaction, non-predicate tests, and evaluated invariants. This includes
the `↑` form of `◇` with a zero lower timing bound. -/
theorem branch_normalization_properties
    {p : IntervalPredicate Clock Var} {R : ExpansionRule Clock Var}
    (hrule : ConcreteRule p R) {B : Judgement Clock Var} (hB : B ∈ R.branches)
    (Λ : ClockResetSet Clock) :
    ∃ Φ, TransitionForm.toTransitionForm? B = some Φ ∧
      ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
        (α : ClockValuation Clock) (k : Judgement.Position P),
        ((Φ.underReset Λ).Satisfies σ P α k ↔
          Judgement.Satisfies σ P (Λ.apply α) k B) ∧
        ((Φ.underReset Λ).NonPredicateSatisfies σ P α k ↔
          Judgement.NonPredicateSatisfies σ P (Λ.apply α) k B) ∧
        ((Φ.underReset Λ).evaluatedInvariant σ P α k ↔
          Judgement.EvaluatedInvariant σ P (Λ.apply α) k B) := by
  classical
  (cases hrule <;>
    simp only [ExpansionRule.plainAnd, ExpansionRule.plainOr,
      ExpansionRule.plainUntil, ExpansionRule.plainRelease,
      ExpansionRule.openEventually, ExpansionRule.openAlways,
      ExpansionRule.upperAlways, ExpansionRule.boundedAlways,
      ExpansionRule.upperEventually, ExpansionRule.boundedEventually,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at hB <;>
    (try split_ifs at hB) <;>
    (try simp only [List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hB) <;>
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    (try simp only [ExpansionRule.upperAlways_defer, ExpansionRule.upperAlways_check,
      ExpansionRule.boundedAlways_defer, ExpansionRule.boundedAlways_check,
      ExpansionRule.boundedAlways_finish, ExpansionRule.upperEventually_defer,
      ExpansionRule.upperEventually_check, ExpansionRule.boundedEventually_defer,
      ExpansionRule.boundedEventually_check, ExpansionRule.boundedEventually_finish,
      Judgement.markedLT_eq_clock, Judgement.markedGT_eq_clock]) <;>
    (try simp only [TransitionForm.toTransitionForm?, Option.bind_some, Option.map_some,
      TransitionForm.unionNext, TransitionForm.ofState, TransitionForm.ofNextState,
      TransitionForm.nextPart_prependReset, TransitionForm.nextPart_union]) <;>
    refine ⟨_, rfl, ?_⟩ <;> intro σ P α k <;>
    by_cases hk : k.1 < P.size <;>
    simp only [TransitionForm.toTransitionForm?, TransitionForm.underReset,
      TransitionForm.prependReset, TransitionForm.union, TransitionForm.unionNext,
      TransitionForm.ofNextState, TransitionForm.ofState,
      StateForm.ofLocal, StateForm.ofClock, StateForm.empty, StateForm.union,
      TransitionForm.Satisfies, StateForm.Satisfies, ClockConstraint.Satisfies,
      Judgement.Satisfies, TransitionForm.NonPredicateSatisfies,
      StateForm.NonPredicateSatisfies, Judgement.NonPredicateSatisfies,
      TransitionForm.evaluatedInvariant, Judgement.EvaluatedInvariant,
      hk, dif_pos, dif_neg,
      ClockResetSet.apply_union_eq_comp, ClockResetSet.apply_empty,
      Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      forall_eq, forall_const, or_imp, forall_and, true_and, and_true,
      false_and, and_false, and_assoc, and_comm, and_left_comm,
      false_implies, implies_true, ↓reduceDIte, iff_self, and_self]

end ConcreteRule

/-- The proved properties of a transition-form representative of `Λ.Ψ`.
This interface retains literal current-predicate provenance, so it admits only
alpha-conversions compatible with that field. General alpha-converted source
and branch representatives are provided separately in `FreshNormalization`. -/
structure BranchRepresentation {Clock Var : Type*} (Λ : ClockResetSet Clock)
    (Ψ : Judgement Clock Var) (B : TransitionForm Clock Var) : Prop where
  currentPredicate_mem : ∀ q, Judgement.predicate q ∈ B.current.locals →
    q ∈ Ψ.currentPredicates
  evaluation : ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P),
    (B.Satisfies σ P α k ↔ Judgement.Satisfies σ P (Λ.apply α) k Ψ) ∧
    (B.NonPredicateSatisfies σ P α k ↔
      Judgement.NonPredicateSatisfies σ P (Λ.apply α) k Ψ) ∧
    (B.evaluatedInvariant σ P α k ↔
      Judgement.EvaluatedInvariant σ P (Λ.apply α) k Ψ)

namespace BranchRepresentation
variable {Clock Var : Type*}

theorem mono {Λ₁ Λ₂ : ClockResetSet Clock} {Ψ : Judgement Clock Var}
    {B : TransitionForm Clock Var} (hsub : Λ₁.Subset Λ₂)
    (hfresh : Disjoint (Λ₂.clocks \ Λ₁.clocks) (Ψ.freeClocks \ Λ₁.clocks))
    (h : BranchRepresentation Λ₁ Ψ B) : BranchRepresentation Λ₂ Ψ B := by
  refine ⟨h.currentPredicate_mem, ?_⟩
  intro σ P α k
  have heq := Judgement.equivalent_of_fresh_reset_extension hsub hfresh σ P α k
  have hi := Judgement.evaluatedInvariant_congr_of_agree
    (ClockResetSet.apply_agree_of_fresh_extension hsub hfresh α) σ P k
  exact ⟨(h.evaluation σ P α k).1.trans heq.1,
    (h.evaluation σ P α k).2.1.trans heq.2,
    (h.evaluation σ P α k).2.2.trans hi⟩

end BranchRepresentation

namespace BranchTransitionForms

/-- A branch representation interface with all obligations proved. Existence
for every concrete branch is established by `ConcreteRule.branch_representation_exists`. -/
def concrete {Clock Var : Type*} : BranchTransitionForms Clock Var where
  relation := BranchRepresentation
  mono := BranchRepresentation.mono
  currentPredicate_mem := fun h hq => h.currentPredicate_mem _ hq
  satisfies_iff := fun h σ P α k => (h.evaluation σ P α k).1
  nonPredicateSatisfies_iff := fun h σ P α k => (h.evaluation σ P α k).2.1
  currentInvariant := by
    intro Ψ Λ B h σ P α k hk hinv
    have hi := ((h.evaluation σ P α k).2.2).2 hinv
    exact Judgement.setInvariant_of_evaluated σ P
      (B.current.resets.apply α) k hk _ hi.1
  nextInvariant := by
    intro Ψ Λ B h σ P α k hnext N hN hinv
    have hi := ((h.evaluation σ P α k).2.2).2 hinv
    have hk : k.1 < P.size := by omega
    simp only [TransitionForm.evaluatedInvariant, hN, dif_pos hk] at hi
    exact Judgement.setInvariant_of_evaluated σ P _ ⟨k.1 + 1, by omega⟩ hnext _ hi.2

end BranchTransitionForms

namespace ConcreteRule
variable {Clock Var : Type*} [DecidableEq Clock]

/-- The structural branch representative, including its enclosing resets. -/
noncomputable def branchTransitionForm
    {p : IntervalPredicate Clock Var} {R : ExpansionRule Clock Var}
    (hrule : ConcreteRule p R) {Ψ : Judgement Clock Var} (hΨ : Ψ ∈ R.branches)
    (Λ : ClockResetSet Clock) : TransitionForm Clock Var :=
  (Classical.choose (hrule.branch_has_transitionForm hΨ)).underReset Λ

/-- The concrete representative satisfies every obligation used by closure,
not just successful structural conversion. -/
theorem branchTransitionForm_represents
    {p : IntervalPredicate Clock Var} {R : ExpansionRule Clock Var}
    (hrule : ConcreteRule p R) {Ψ : Judgement Clock Var} (hΨ : Ψ ∈ R.branches)
    (Λ : ClockResetSet Clock) :
    BranchRepresentation Λ Ψ (hrule.branchTransitionForm hΨ Λ) := by
  obtain ⟨F, hF, heval⟩ := hrule.branch_normalization_properties hΨ Λ
  have heq : Classical.choose (hrule.branch_has_transitionForm hΨ) = F :=
    Option.some.inj ((Classical.choose_spec (hrule.branch_has_transitionForm hΨ)).symm.trans hF)
  unfold branchTransitionForm
  rw [heq]
  refine ⟨?_, heval⟩
  intro q hq
  exact (TransitionForm.toTransitionForm_currentPredicates Ψ hF q).1 hq

/-- Totality of the concrete interface on every registered rule branch and
any enclosing reset set. -/
theorem branch_representation_exists
    {p : IntervalPredicate Clock Var} {R : ExpansionRule Clock Var}
    (hrule : ConcreteRule p R) {Ψ : Judgement Clock Var} (hΨ : Ψ ∈ R.branches)
    (Λ : ClockResetSet Clock) :
    ∃ B, (BranchTransitionForms.concrete : BranchTransitionForms Clock Var).relation Λ Ψ B :=
  ⟨hrule.branchTransitionForm hΨ Λ, hrule.branchTransitionForm_represents hΨ Λ⟩

/-- Restore transition form after inserting an actual rule branch. The
compatibility hypothesis is the reset consistency and freshness
condition after any necessary alpha-conversion; it is not a semantic assumption. -/
theorem branch_normalization_in_context
    {p : IntervalPredicate Clock Var} {R : ExpansionRule Clock Var}
    (hrule : ConcreteRule p R) {Ψ : Judgement Clock Var} (hΨ : Ψ ∈ R.branches)
    (Φ : TransitionForm Clock Var)
    (hcompat : Φ.UnionCompatible (hrule.branchTransitionForm hΨ Φ.current.resets)) :
    ∃ Φhat : TransitionForm Clock Var,
      Φhat = Φ.union (hrule.branchTransitionForm hΨ Φ.current.resets) ∧
      (Φ ⊑ Φhat) ∧ (hrule.branchTransitionForm hΨ Φ.current.resets ⊑ Φhat) ∧
      ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
        (α : ClockValuation Clock) (k : Judgement.Position P),
        Φhat.Satisfies σ P α k ↔
          Φ.Satisfies σ P α k ∧
            Judgement.Satisfies σ P (Φ.current.resets.apply α) k Ψ := by
  refine ⟨_, rfl, hcompat.leftSubsumed, hcompat.rightSubsumed, ?_⟩
  intro σ P α k
  rw [TransitionForm.satisfies_union_iff _ _ hcompat.leftSubsumed
    hcompat.rightSubsumed hcompat.currentConsistent hcompat.nextConsistent]
  exact and_congr Iff.rfl
    ((hrule.branchTransitionForm_represents hΨ Φ.current.resets).evaluation σ P α k).1

end ConcreteRule

namespace BranchTransitionForms
variable {Clock Var : Type*} [DecidableEq Clock]

/-- One-step invariant preservation with the proved branch representation
interface, without an externally supplied `BranchTransitionForms` parameter. -/
theorem concrete_expansion_preservesInvariantAt
    {p : IntervalPredicate Clock Var} {σ : FiniteSignal Var}
    {Φ Φ' : TransitionForm Clock Var}
    (hexp : (concrete : BranchTransitionForms Clock Var).expansionRules.PExpansion p Φ Φ')
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P) (hk : k.1 < P.size)
    (hΦ' : Φ'.NonPredicateSatisfies σ P α k) (hinv : Φ.InvariantAt P α k hk) :
    Φ'.InvariantAt P α k hk :=
  concrete.expansion_preservesInvariantAt hexp P α k hk hΦ' hinv

/-- Closure invariant preservation using the same concrete interface. This
is conditional on being a closure; it does not assert existence of a closure. -/
theorem concrete_closure_preservesInvariantAt
    {σ : FiniteSignal Var} {Φ Φc : TransitionForm Clock Var}
    (hclosure : (concrete : BranchTransitionForms Clock Var).expansionRules.IsClosure Φ Φc)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P) (hk : k.1 < P.size)
    (hΦc : Φc.NonPredicateSatisfies σ P α k) (hinv : Φ.InvariantAt P α k hk) :
    Φc.InvariantAt P α k hk :=
  concrete.closure_preservesInvariantAt hclosure P α k hk hΦc hinv

end BranchTransitionForms

end STLTableau
