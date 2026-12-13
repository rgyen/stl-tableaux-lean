/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Derivation.Branches.RawBranchUpperShape

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

set_option maxHeartbeats 12000000 in
-- Every concrete rule branch is inspected; this includes the conditional lists.
set_option linter.unusedSimpArgs false in
/-- An ordinary plain-to-plain current step contains no clock syntax.
In particular, this assertion excludes temporal opening branches. -/
theorem RawBranch.plain_child_clockFree [DecidableEq Clock]
    {p : Predicate Clock Var} {B : MixedJ Clock Var} (h : RawBranch p B)
    {θ φ : Formula Var} (hp : p = .plain θ)
    (hq : Predicate.plain φ ∈ B.currentPredicates) : syntaxClocks B = ∅ := by
  cases h with
  | finite hr hb =>
    (cases hr <;>
      simp only [ExpansionRule.plainAnd,ExpansionRule.plainOr,ExpansionRule.plainUntil,
        ExpansionRule.plainRelease,ExpansionRule.openEventually,ExpansionRule.openAlways,
        ExpansionRule.upperAlways,ExpansionRule.boundedAlways,ExpansionRule.upperEventually,
        ExpansionRule.boundedEventually,List.mem_cons,List.not_mem_nil,or_false,
          List.mem_append] at hb <;>
      (try split_ifs at hb) <;>
      (try simp only [List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hb) <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals simp_all [ExpansionRule.upperAlways_defer,ExpansionRule.upperAlways_check,
      ExpansionRule.boundedAlways_defer,ExpansionRule.boundedAlways_check,
        ExpansionRule.boundedAlways_finish,
      ExpansionRule.upperEventually_defer,ExpansionRule.upperEventually_check,
      ExpansionRule.boundedEventually_defer,ExpansionRule.boundedEventually_check,
        ExpansionRule.boundedEventually_finish,
      UnboundedClocked.upperAlwaysDefer,UnboundedClocked.upperAlwaysCheck,
      UnboundedClocked.boundedAlwaysDefer,UnboundedClocked.boundedAlwaysCheck,
      UnboundedClocked.alwaysWait,UnboundedClocked.alwaysLast,
      UnboundedClocked.upperEventuallyDefer,UnboundedClocked.upperEventuallyCheck,
      UnboundedClocked.boundedEventuallyDefer,UnboundedClocked.boundedEventuallyCheck,
      UnboundedClocked.boundedEventuallyFinish,UnboundedClocked.Node.lt,UnboundedClocked.Node.gt,
      STLTableau.Judgement.markedLT_eq_clock,STLTableau.Judgement.markedGT_eq_clock,
      Section3.Judgement.ofFinite,Section3.Predicate.ofFinite,
      Section3.Judgement.currentPredicates,timedFormula,syntaxClocks]
  | infinite hr hb =>
    (cases hr <;>
      simp only [UnboundedClocked.upperAlwaysBranches,UnboundedClocked.boundedAlwaysBranches,
        UnboundedClocked.upperEventuallyBranches,UnboundedClocked.boundedEventuallyBranches,
        List.mem_cons,List.not_mem_nil,or_false,List.mem_append] at hb <;>
      (try split_ifs at hb) <;>
      (try simp only [List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hb) <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals simp_all [ExpansionRule.upperAlways_defer,ExpansionRule.upperAlways_check,
      ExpansionRule.boundedAlways_defer,ExpansionRule.boundedAlways_check,
        ExpansionRule.boundedAlways_finish,
      ExpansionRule.upperEventually_defer,ExpansionRule.upperEventually_check,
      ExpansionRule.boundedEventually_defer,ExpansionRule.boundedEventually_check,
        ExpansionRule.boundedEventually_finish,
      UnboundedClocked.upperAlwaysDefer,UnboundedClocked.upperAlwaysCheck,
      UnboundedClocked.boundedAlwaysDefer,UnboundedClocked.boundedAlwaysCheck,
      UnboundedClocked.alwaysWait,UnboundedClocked.alwaysLast,
      UnboundedClocked.upperEventuallyDefer,UnboundedClocked.upperEventuallyCheck,
      UnboundedClocked.boundedEventuallyDefer,UnboundedClocked.boundedEventuallyCheck,
      UnboundedClocked.boundedEventuallyFinish,UnboundedClocked.Node.lt,UnboundedClocked.Node.gt,
      Section3.Judgement.ofUnbounded,Section3.Predicate.ofUnbounded,
      Section3.Judgement.currentPredicates,timedFormula,syntaxClocks]
  | opening c m kind a φ =>
    cases kind <;> simp_all [UnboundedClocked.opening,UnboundedClocked.formula,timedFormula,
      Section3.Judgement.ofUnbounded,Section3.Predicate.ofUnbounded,
        Section3.Judgement.currentPredicates,timedFormula,syntaxClocks]


set_option maxHeartbeats 12000000 in
-- Exhaustive source/current-child analysis of the unchanged raw catalogue.
set_option linter.unusedSimpArgs false in
/-- A clocked upper predicate can only emit its own unclocked body. -/
theorem RawBranch.upper_plain_body [DecidableEq Clock]
    {p : Predicate Clock Var} {B : MixedJ Clock Var} (h : RawBranch p B)
    {c : Clock} {m : Marker} {kind : TemporalKind} {I : TimeInterval} {θ φ : Formula Var}
    (hp : p = .upper c m kind I θ)
    (hq : Predicate.plain φ ∈ B.currentPredicates) : φ = θ := by
  cases h with
  | finite hr hb =>
    (cases hr <;>
      simp only [ExpansionRule.plainAnd,ExpansionRule.plainOr,ExpansionRule.plainUntil,
        ExpansionRule.plainRelease,ExpansionRule.openEventually,ExpansionRule.openAlways,
        ExpansionRule.upperAlways,ExpansionRule.boundedAlways,ExpansionRule.upperEventually,
        ExpansionRule.boundedEventually,List.mem_cons,List.not_mem_nil,or_false,
          List.mem_append] at hb <;>
      (try split_ifs at hb) <;>
      (try simp only [List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hb) <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals simp_all [ExpansionRule.upperAlways_defer,ExpansionRule.upperAlways_check,
      ExpansionRule.boundedAlways_defer,ExpansionRule.boundedAlways_check,
        ExpansionRule.boundedAlways_finish,
      ExpansionRule.upperEventually_defer,ExpansionRule.upperEventually_check,
      ExpansionRule.boundedEventually_defer,ExpansionRule.boundedEventually_check,
        ExpansionRule.boundedEventually_finish,
      UnboundedClocked.upperAlwaysDefer,UnboundedClocked.upperAlwaysCheck,
      UnboundedClocked.boundedAlwaysDefer,UnboundedClocked.boundedAlwaysCheck,
      UnboundedClocked.alwaysWait,UnboundedClocked.alwaysLast,
      UnboundedClocked.upperEventuallyDefer,UnboundedClocked.upperEventuallyCheck,
      UnboundedClocked.boundedEventuallyDefer,UnboundedClocked.boundedEventuallyCheck,
      UnboundedClocked.boundedEventuallyFinish,UnboundedClocked.Node.lt,UnboundedClocked.Node.gt,
      STLTableau.Judgement.markedLT_eq_clock,STLTableau.Judgement.markedGT_eq_clock,
      Section3.Judgement.ofFinite,Section3.Predicate.ofFinite,
      Section3.Judgement.currentPredicates,timedFormula,syntaxClocks]
  | infinite hr hb =>
    (cases hr <;>
      simp only [UnboundedClocked.upperAlwaysBranches,UnboundedClocked.boundedAlwaysBranches,
        UnboundedClocked.upperEventuallyBranches,UnboundedClocked.boundedEventuallyBranches,
        List.mem_cons,List.not_mem_nil,or_false,List.mem_append] at hb <;>
      (try split_ifs at hb) <;>
      (try simp only [List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hb) <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals simp_all [ExpansionRule.upperAlways_defer,ExpansionRule.upperAlways_check,
      ExpansionRule.boundedAlways_defer,ExpansionRule.boundedAlways_check,
        ExpansionRule.boundedAlways_finish,
      ExpansionRule.upperEventually_defer,ExpansionRule.upperEventually_check,
      ExpansionRule.boundedEventually_defer,ExpansionRule.boundedEventually_check,
        ExpansionRule.boundedEventually_finish,
      UnboundedClocked.upperAlwaysDefer,UnboundedClocked.upperAlwaysCheck,
      UnboundedClocked.boundedAlwaysDefer,UnboundedClocked.boundedAlwaysCheck,
      UnboundedClocked.alwaysWait,UnboundedClocked.alwaysLast,
      UnboundedClocked.upperEventuallyDefer,UnboundedClocked.upperEventuallyCheck,
      UnboundedClocked.boundedEventuallyDefer,UnboundedClocked.boundedEventuallyCheck,
      UnboundedClocked.boundedEventuallyFinish,UnboundedClocked.Node.lt,UnboundedClocked.Node.gt,
      Section3.Judgement.ofUnbounded,Section3.Predicate.ofUnbounded,
      Section3.Judgement.currentPredicates,timedFormula,syntaxClocks]
  | opening c m kind a φ =>
    cases kind <;> simp_all [UnboundedClocked.opening,UnboundedClocked.formula,timedFormula,
      Section3.Judgement.ofUnbounded,Section3.Predicate.ofUnbounded,
        Section3.Judgement.currentPredicates,timedFormula,syntaxClocks]


set_option linter.unusedSimpArgs false in
/-- A syntactic check instance with any two distinct chosen names. No
satisfaction premise is needed for membership in the rule schema. -/
theorem upper_plain_instance [DecidableEq Clock] (c d : Clock) (m : Marker)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) (hcd : c ≠ d) :
    ∃ B : MixedJ Clock Var, RawBranch (.upper c m kind I φ) B ∧
      Predicate.plain φ ∈ B.currentPredicates ∧ resetNames B ⊆ {c,d} := by
  classical
  cases I with
  | bounded I =>
    cases kind with
    | always =>
      refine ⟨Judgement.ofFinite (STLTableau.Judgement.conj (.predicate (.plain φ))
        (.next (.conj (.clock c .gt ⟨I.lower, I.lower_nonnegative⟩) .terminal))),
        .finite (.upperAlways c d m I φ hcd) ?_, ?_, ?_⟩
      · simp [ExpansionRule.upperAlways]
      · simp [Judgement.ofFinite, Section3.Judgement.currentPredicates, Predicate.ofFinite]
      · simp [Judgement.ofFinite, resetNames]
    | eventually =>
      by_cases hz : I.lower = 0
      · refine ⟨Judgement.ofFinite (STLTableau.Judgement.predicate (.plain φ)),
        .finite (.upperEventually c d m I φ hcd) ?_,
          by simp [Judgement.ofFinite, Judgement.ofUnbounded, Section3.Judgement.currentPredicates,
            Predicate.ofFinite], by simp [Judgement.ofFinite, Judgement.ofUnbounded, resetNames]⟩
        simp [ExpansionRule.upperEventually, hz, Judgement.ofFinite]
      · refine ⟨Judgement.ofFinite (ExpansionRule.upperEventually_check c d m .closed I φ),
          .finite (.upperEventually c d m I φ hcd) ?_, ?_, ?_⟩
        · simp [ExpansionRule.upperEventually, hz]
        · simp [ExpansionRule.upperEventually_check, Judgement.ofFinite,
            Section3.Judgement.currentPredicates, Predicate.ofFinite]
        · simp [ExpansionRule.upperEventually_check, Judgement.ofFinite,
            resetNames, ClockResetSet.clocks_union, STLTableau.Judgement.markedGT_eq_clock,
            UnboundedClocked.Node.gt, Set.subset_def]
  | unbounded a =>
    cases kind with
    | always =>
      refine ⟨Judgement.ofUnbounded (UnboundedClocked.alwaysLast c a φ),
        .infinite (.upperAlways c d m a φ hcd) ?_, ?_, ?_⟩
      · simp [UnboundedClocked.upperAlwaysBranches]
      · simp [UnboundedClocked.alwaysLast, Judgement.ofUnbounded,
          Section3.Judgement.currentPredicates, Predicate.ofUnbounded]
      · simp [UnboundedClocked.alwaysLast, Judgement.ofUnbounded, resetNames]
    | eventually =>
      by_cases hz : a = 0
      · refine ⟨Judgement.ofUnbounded (UnboundedClocked.Node.plain φ),
        .infinite (.upperEventually c d m a φ hcd) ?_,
          by simp [Judgement.ofFinite, Judgement.ofUnbounded, Section3.Judgement.currentPredicates,
            Predicate.ofFinite], by simp [Judgement.ofFinite, Judgement.ofUnbounded, resetNames]⟩
        simp [UnboundedClocked.upperEventuallyBranches, hz, Judgement.ofUnbounded]
      · refine ⟨Judgement.ofUnbounded
          (UnboundedClocked.upperEventuallyCheck c d m .closed a φ),
          .infinite (.upperEventually c d m a φ hcd) ?_, ?_, ?_⟩
        · simp [UnboundedClocked.upperEventuallyBranches, hz]
        · simp [UnboundedClocked.upperEventuallyCheck, Judgement.ofUnbounded,
            Section3.Judgement.currentPredicates, Predicate.ofUnbounded]
        · simp [UnboundedClocked.upperEventuallyCheck, Judgement.ofUnbounded,
            resetNames, ClockResetSet.clocks_union, STLTableau.Judgement.markedGT_eq_clock,
            UnboundedClocked.Node.gt, Set.subset_def]

end STLTableau.Section4.Finiteness
