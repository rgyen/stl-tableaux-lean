import STLTableaux.Tableau.Construction.Tableau
import STLTableaux.Syntax.Section3Judgements

/-! Right-clock age in literal bounded propagation branches. This proves
preservation after a right endpoint has been represented. It does not establish
where that endpoint originated or how many distinct source intervals exist. -/
namespace STLTableau.Section4.Finiteness.RightClockAge
open Section3
variable {Clock Var : Type*}

/-- An absolute right endpoint represented by clock age at absolute time t. -/
def endpoint (d : Clock) (t : ℝ) (α : ClockValuation Clock) : ℝ := t - (α d : ℝ)

theorem endpoint_elapse (d : Clock) (t : ℝ) (α : ClockValuation Clock) (δ : NNReal) :
    endpoint d (t + δ) (ClockResetSet.elapse α δ) = endpoint d t α := by
  simp only [endpoint,ClockResetSet.elapse,NNReal.coe_add]
  ring

theorem endpoint_reset (d : Clock) (t : ℝ) (α : ClockValuation Clock)
    (R : ClockResetSet Clock) (h : R.value d = none) :
    endpoint d t (R.apply α) = endpoint d t α := by
  unfold endpoint ClockResetSet.apply
  rw [h]

/-- The actual check branch resets c, including when this reset is inside next.
Its right d age is retained precisely because c and d are distinct. -/
theorem endpoint_left_reset [DecidableEq Clock] (c d : Clock) (hcd : c ≠ d)
    (t : ℝ) (α : ClockValuation Clock) (a : NNReal) :
    endpoint d t ((ClockResetSet.singleton c a).apply α) = endpoint d t α := by
  apply endpoint_reset
  simp [ClockResetSet.singleton,hcd.symm]

/-- Exact age at the descendant of a check branch: time elapses first, then
only the left clock is reset by the actual next-scoped reset assignment. -/
theorem right_age_after_next_left_reset [DecidableEq Clock]
    (c d : Clock) (hcd : c ≠ d) (α : ClockValuation Clock) (δ a : NNReal) :
    (ClockResetSet.singleton c a).apply (ClockResetSet.elapse α δ) d = α d + δ := by
  rw [ClockResetSet.apply_singleton_of_ne a _ hcd.symm]
  rfl

theorem endpoint_after_next_left_reset [DecidableEq Clock]
    (c d : Clock) (hcd : c ≠ d) (t : ℝ) (α : ClockValuation Clock) (δ a : NNReal) :
    endpoint d (t + δ) ((ClockResetSet.singleton c a).apply (ClockResetSet.elapse α δ)) =
      endpoint d t α :=
  (endpoint_left_reset c d hcd _ _ a).trans (endpoint_elapse d t α δ)

/-- All nested reset scopes exclude d; next and conjunction are traversed. -/
def NoRightReset (d : Clock) : Section3.Judgement Clock Var → Prop
  | .reset R Ψ => R.value d = none ∧ NoRightReset d Ψ
  | .next Ψ => NoRightReset d Ψ
  | .conj Φ Ψ => NoRightReset d Φ ∧ NoRightReset d Ψ
  | _ => True

def finiteRule [DecidableEq Clock] (kind : TemporalKind) (c d : Clock)
    (b q : Marker) (I : BoundedTimeInterval) (φ : Formula Var) : ExpansionRule Clock Var :=
  match kind with
  | .always => ExpansionRule.boundedAlways c d b q I φ
  | .eventually => ExpansionRule.boundedEventually c d b q I φ

def unboundedBranches [DecidableEq Clock] (kind : TemporalKind) (c d : Clock)
    (b q : Marker) (a : NNReal) (φ : Formula Var) : List (UnboundedClocked.Node Clock Var) :=
  match kind with
  | .always => UnboundedClocked.boundedAlwaysBranches c d b q a φ
  | .eventually => UnboundedClocked.boundedEventuallyBranches c d b q a φ

/-- Every literal finite bounded branch, including both propagating schemas,
resets only its left clock or no clock. The finishing schemas satisfy this too. -/
theorem finite_bounded_no_right_reset [DecidableEq Clock]
    (kind : TemporalKind) (c d : Clock) (hcd : c ≠ d) (b q : Marker)
    (I : BoundedTimeInterval) (φ : Formula Var) (B : STLTableau.Judgement Clock Var)
    (hB : B ∈ (finiteRule kind c d b q I φ).branches) :
    NoRightReset d (Section3.Judgement.ofFinite B) := by
  cases kind <;>
    simp only [finiteRule,ExpansionRule.boundedAlways,ExpansionRule.boundedEventually,
      List.mem_cons,List.not_mem_nil,or_false] at hB
  all_goals
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases b <;> cases q
  all_goals simp [NoRightReset,Section3.Judgement.ofFinite,
    ExpansionRule.boundedAlways_defer,ExpansionRule.boundedAlways_check,
    ExpansionRule.boundedAlways_finish,ExpansionRule.boundedEventually_defer,
    ExpansionRule.boundedEventually_check,ExpansionRule.boundedEventually_finish,
    STLTableau.Judgement.markedLT,STLTableau.Judgement.markedGT,
    Marker.imp,Marker.conj,Marker.notConj,Marker.complement,
    ClockResetSet.singleton,hcd.symm]

/-- The same syntactic fact for the actual infinite-bound versions. -/
theorem unbounded_bounded_no_right_reset [DecidableEq Clock]
    (kind : TemporalKind) (c d : Clock) (hcd : c ≠ d) (b q : Marker)
    (a : NNReal) (φ : Formula Var) (B : UnboundedClocked.Node Clock Var)
    (hB : B ∈ unboundedBranches kind c d b q a φ) :
    NoRightReset d (Section3.Judgement.ofUnbounded B) := by
  cases kind <;>
    simp only [unboundedBranches,UnboundedClocked.boundedAlwaysBranches,
      UnboundedClocked.boundedEventuallyBranches,List.mem_cons,List.not_mem_nil,or_false] at hB
  all_goals rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases b <;> cases q
  all_goals simp [NoRightReset,Section3.Judgement.ofUnbounded,
    UnboundedClocked.boundedAlwaysDefer,UnboundedClocked.boundedAlwaysCheck,
    UnboundedClocked.alwaysWait,UnboundedClocked.alwaysLast,
    UnboundedClocked.boundedEventuallyDefer,UnboundedClocked.boundedEventuallyCheck,
    UnboundedClocked.boundedEventuallyFinish,UnboundedClocked.Node.lt,
    UnboundedClocked.Node.gt,ClockResetSet.singleton,hcd.symm]

end STLTableau.Section4.Finiteness.RightClockAge
