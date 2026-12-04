import STLTableaux.Finiteness.Inventory.RootClockConstants
import STLTableaux.Finiteness.Derivation.Branches.RawBranchNormalization

/-! Immediate-source constants of actual raw branches. Plain expansions only
 introduce zero; clocked expansions use their own interval endpoints. Numeric
 provenance does not assert that shared clock names have a consistent owner. -/
namespace STLTableau.Section4.Finiteness
open Section3
open STLTableau.ExpansionRule
open Finiteness
open scoped STL
variable {Clock Var : Type*}

noncomputable def branchConstants : Predicate Clock Var → Finset NNReal
  | .plain _ => {0}
  | .upper _ _ _ I _ | .bounded _ _ _ _ _ I _ => intervalClockConstants I

/-- All literal numeric annotations, retaining their clock names and including
 next payloads and reset binders even when a later union overwrites them. -/
def RawConstantsWithin (C : Finset NNReal) : MixedJ Clock Var → Prop
  | .clock _ _ a => a ∈ C
  | .conj J K => RawConstantsWithin C J ∧ RawConstantsWithin C K
  | .reset R J => ResetConstantsWithin C R ∧ RawConstantsWithin C J
  | .next J => RawConstantsWithin C J
  | _ => True

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
private theorem finite_literal_constants [DecidableEq Clock]
    {p : IntervalPredicate Clock Var} {R : ExpansionRule Clock Var}
    (hr : STLTableau.ConcreteRule p R) {Ψ : STLTableau.Judgement Clock Var}
    (hΨ : Ψ ∈ R.branches) :
    RawConstantsWithin (branchConstants (Predicate.ofFinite p)) (Judgement.ofFinite Ψ) := by
  (cases hr <;>
    simp only [plainAnd,plainOr,plainUntil,plainRelease,openEventually,openAlways,
      upperAlways,boundedAlways,upperEventually,boundedEventually,
      List.mem_cons,List.not_mem_nil,or_false,List.mem_append] at hΨ <;>
    (try split_ifs at hΨ) <;>
    (try simp only [List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hΨ) <;>
    rcases hΨ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    (try simp only [upperAlways_defer,upperAlways_check,boundedAlways_defer,boundedAlways_check,
      boundedAlways_finish,upperEventually_defer,upperEventually_check,
      boundedEventually_defer,boundedEventually_check,boundedEventually_finish,
      STLTableau.Judgement.markedLT_eq_clock,STLTableau.Judgement.markedGT_eq_clock] )
  all_goals simp [RawConstantsWithin,Judgement.ofFinite,Judgement.ofUnbounded,
    branchConstants,Predicate.ofFinite,Predicate.ofUnbounded,intervalClockConstants]
  all_goals repeat' first | apply And.intro | exact reset_empty _ | refine reset_singleton _ _ _ ?_ | refine reset_union _ _ _ ?_ ?_
  all_goals try simp [branchConstants,intervalClockConstants]

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
private theorem infinite_literal_constants [DecidableEq Clock]
    {p : UnboundedClocked.Predicate Clock Var} {Bs : List (UnboundedClocked.Node Clock Var)}
    (hr : UnboundedClocked.ConcreteRule p Bs) {Ψ : UnboundedClocked.Node Clock Var}
    (hΨ : Ψ ∈ Bs) :
    RawConstantsWithin (branchConstants (Predicate.ofUnbounded p)) (Judgement.ofUnbounded Ψ) := by
  open UnboundedClocked in
    (cases hr <;>
      simp only [upperAlwaysBranches, boundedAlwaysBranches, upperEventuallyBranches,
        boundedEventuallyBranches, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_append] at hΨ <;>
      (try split_ifs at hΨ) <;>
      (try simp only [List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hΨ) <;>
      rcases hΨ with rfl | rfl | rfl | rfl | rfl | rfl) <;>
      (try simp only [upperAlwaysDefer, upperAlwaysCheck, boundedAlwaysDefer, boundedAlwaysCheck,
        alwaysWait, alwaysLast, upperEventuallyDefer, upperEventuallyCheck,
        boundedEventuallyDefer, boundedEventuallyCheck, boundedEventuallyFinish,
        UnboundedClocked.Node.lt, UnboundedClocked.Node.gt] )
  all_goals simp [RawConstantsWithin,Judgement.ofFinite,Judgement.ofUnbounded,
    branchConstants,Predicate.ofFinite,Predicate.ofUnbounded,intervalClockConstants]
  all_goals repeat' first | apply And.intro | exact reset_empty _ | refine reset_singleton _ _ _ ?_ | refine reset_union _ _ _ ?_ ?_
  all_goals try simp [branchConstants,intervalClockConstants]

theorem RawBranch.raw_constants [DecidableEq Clock]
    {p : Predicate Clock Var} {B : MixedJ Clock Var} (h : RawBranch p B) :
    RawConstantsWithin (branchConstants p) B := by
  cases h with
  | finite hr hm => exact finite_literal_constants hr hm
  | infinite hr hm => exact infinite_literal_constants hr hm
  | opening c m kind a φ =>
      cases kind <;> simp [UnboundedClocked.opening,Judgement.ofUnbounded,
        RawConstantsWithin,branchConstants]
      all_goals apply reset_singleton; simp

end STLTableau.Section4.Finiteness
