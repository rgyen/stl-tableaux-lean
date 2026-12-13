/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Finiteness.Derivation.BoundaryInvariant
import STLTableaux.Finiteness.Derivation.BoundaryReplacementSupport
import STLTableaux.Finiteness.Derivation.BoundaryRuleConditions
import STLTableauxArchive.Finiteness.Derivation.BoundaryBranchConditions

/-! Specializations of boundary replacement to individual check and defer branches. -/

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

/-- Optional extension is always sound: its upper output implies the old
input in the `↑↓` form. Satisfaction of the added unclocked predicate is a consequence, not
a hypothesis. -/
theorem boundary_extension_sound (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) (R : ClockResetSet Clock)
    (c d : Clock) (m ℓ : Marker) (kind : TemporalKind) (I : TimeInterval)
    (φ : Formula Var) (hd : (R.apply α d : ℝ) = 0)
    (hm : ∀ hk : k.1 < P.size, ℓ = (P.interval ⟨k.1,hk⟩).leftBoundary)
    (hc : (0 : ℝ) <[Marker.imp ℓ m] (R.apply α c : ℝ)) :
    Judgement.holds σ P α k (.reset R (.predicate (.upper c m kind I φ))) →
    Judgement.holds σ P α k
      (.reset R (.predicate (.bounded c d m (¬ₘ ℓ) kind I φ))) := by
  intro h
  exact ((boundary_merge_under_reset σ P α k R c d m ℓ kind I φ hd hm hc).2 h).1

/-- Fixed-signal optional extension also leaves the whole remaining body in
place, including every future use of an inherited reset binding. -/
theorem boundary_extension_with_body_iff_of_plain (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) (R : ClockResetSet Clock)
    (c d : Clock) (m ℓ : Marker) (kind : TemporalKind) (I : TimeInterval)
    (φ : Formula Var) (Ξ : Section3.Judgement Clock Var) (hd : (R.apply α d : ℝ) = 0)
    (hm : ∀ hk : k.1 < P.size, ℓ = (P.interval ⟨k.1,hk⟩).leftBoundary)
    (hc : (0 : ℝ) <[Marker.imp ℓ m] (R.apply α c : ℝ))
    (hplain : Judgement.holds σ P α k (.predicate (.plain (timedFormula kind I φ)))) :
    Judgement.holds σ P α k (.reset R
      (.conj (.predicate (.bounded c d m (¬ₘ ℓ) kind I φ)) Ξ)) ↔
    Judgement.holds σ P α k
      (.reset R (.conj (.predicate (.upper c m kind I φ)) Ξ)) := by
  exact and_congr
    (boundary_extension_iff_of_plain σ P α k R c d m ℓ kind I φ hd hm hc hplain) Iff.rfl

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

/-- Defer branch conditions for the `↑` form of `□` with bounded timing. -/
theorem finite_upperAlways_defer_conditions [DecidableEq Clock] (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (i : Fin P.size) (hn : i.1 + 1 < P.size) (c d : Clock) (b m : Marker)
    (I : BoundedTimeInterval) (φ : Formula Var) (hcd : c ≠ d)
    (h : STLTableau.satisfies σ P α ⟨i.1,by omega⟩ (STLTableau.ExpansionRule.upperAlways_defer c d b m I φ)) :
    let β := (ClockResetSet.singleton d 0).apply
      (ClockResetSet.elapse α (STLTableau.Judgement.duration P i))
    m = (P.interval ⟨i.1+1,hn⟩).leftBoundary ∧ (β d : ℝ) = 0 ∧
      (0 : ℝ) <[Marker.imp m b] (β c : ℝ) := by
  apply defer_next_body_conditions σ P α i hn c d b m .always (.bounded I) φ hcd
  have hi := i.isLt
  simp only [Section3.Judgement.holds, dif_pos hi, dif_pos hn]
  simp only [STLTableau.ExpansionRule.upperAlways_defer, STLTableau.satisfies, dif_pos hi, dif_pos hn] at h
  exact h.2

/-- Defer branch conditions for the `↑` form of `□` with unbounded timing. -/
theorem unbounded_upperAlways_defer_conditions [DecidableEq Clock] (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (i : Fin P.size) (hn : i.1 + 1 < P.size) (c d : Clock) (b m : Marker)
    (a : NNReal) (φ : Formula Var) (hcd : c ≠ d)
    (h : UnboundedClocked.Node.holds σ P α ⟨i.1,by omega⟩ (UnboundedClocked.upperAlwaysDefer c d b m a φ)) :
    let β := (ClockResetSet.singleton d 0).apply
      (ClockResetSet.elapse α (STLTableau.Judgement.duration P i))
    m = (P.interval ⟨i.1+1,hn⟩).leftBoundary ∧ (β d : ℝ) = 0 ∧
      (0 : ℝ) <[Marker.imp m b] (β c : ℝ) := by
  apply defer_next_body_conditions σ P α i hn c d b m .always (.unbounded a) φ hcd
  have hi := i.isLt
  simp only [Section3.Judgement.holds, dif_pos hi, dif_pos hn]
  simp only [UnboundedClocked.upperAlwaysDefer, UnboundedClocked.Node.holds, dif_pos hi, dif_pos hn] at h
  exact h.2

/-- Defer branch conditions for the `↑` form of `◇` with bounded timing. -/
theorem finite_upperEventually_defer_conditions [DecidableEq Clock] (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (i : Fin P.size) (hn : i.1 + 1 < P.size) (c d : Clock) (b m : Marker)
    (I : BoundedTimeInterval) (φ : Formula Var) (hcd : c ≠ d)
    (h : STLTableau.satisfies σ P α ⟨i.1,by omega⟩ (STLTableau.ExpansionRule.upperEventually_defer c d b m I φ)) :
    let β := (ClockResetSet.singleton d 0).apply
      (ClockResetSet.elapse α (STLTableau.Judgement.duration P i))
    m = (P.interval ⟨i.1+1,hn⟩).leftBoundary ∧ (β d : ℝ) = 0 ∧
      (0 : ℝ) <[Marker.imp m b] (β c : ℝ) := by
  apply defer_next_body_conditions σ P α i hn c d b m .eventually (.bounded I) φ hcd
  have hi := i.isLt
  simp only [Section3.Judgement.holds, dif_pos hi, dif_pos hn]
  simp only [STLTableau.ExpansionRule.upperEventually_defer, STLTableau.satisfies, dif_pos hi, dif_pos hn] at h
  exact h.2

/-- Defer branch conditions for the `↑` form of `◇` with unbounded timing. -/
theorem unbounded_upperEventually_defer_conditions [DecidableEq Clock] (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (i : Fin P.size) (hn : i.1 + 1 < P.size) (c d : Clock) (b m : Marker)
    (a : NNReal) (φ : Formula Var) (hcd : c ≠ d)
    (h : UnboundedClocked.Node.holds σ P α ⟨i.1,by omega⟩ (UnboundedClocked.upperEventuallyDefer c d b m a φ)) :
    let β := (ClockResetSet.singleton d 0).apply
      (ClockResetSet.elapse α (STLTableau.Judgement.duration P i))
    m = (P.interval ⟨i.1+1,hn⟩).leftBoundary ∧ (β d : ℝ) = 0 ∧
      (0 : ℝ) <[Marker.imp m b] (β c : ℝ) := by
  apply defer_next_body_conditions σ P α i hn c d b m .eventually (.unbounded a) φ hcd
  have hi := i.isLt
  simp only [Section3.Judgement.holds, dif_pos hi, dif_pos hn]
  simp only [UnboundedClocked.upperEventuallyDefer, UnboundedClocked.Node.holds, dif_pos hi, dif_pos hn] at h
  exact h

/-- The check branch of the `↑` form of `□` with bounded timing gives
the next left marker. The two resets give the numeric conditions. -/
theorem finite_upperAlways_check_conditions [DecidableEq Clock] (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (i : Fin P.size) (hn : i.1 + 1 < P.size) (c d : Clock) (b m : Marker)
    (I : BoundedTimeInterval) (φ : Formula Var) (hcd : c ≠ d)
    (h : STLTableau.satisfies σ P α ⟨i.1,by omega⟩ (STLTableau.ExpansionRule.upperAlways_check c d b m I φ)) :
    let β := ((ClockResetSet.singleton c (⟨I.lower,I.lower_nonnegative⟩ : NNReal)).union
      (ClockResetSet.singleton d 0)).apply
        (ClockResetSet.elapse α (STLTableau.Judgement.duration P i))
    m = (P.interval ⟨i.1+1,hn⟩).leftBoundary ∧ (β d : ℝ) = 0 ∧
      (0 : ℝ) <[Marker.imp m m] (β c : ℝ) := by
  have hi := i.isLt
  simp only [STLTableau.ExpansionRule.upperAlways_check, STLTableau.satisfies, dif_pos hi, dif_pos hn] at h
  exact ⟨h.2.2.2.symm, check_successor_numeric _ c d (⟨I.lower,I.lower_nonnegative⟩ : NNReal) m hcd⟩

/-- The check branch of the `↑` form of `□` with unbounded timing gives
the next left marker. The two resets give the numeric conditions. -/
theorem unbounded_upperAlways_check_conditions [DecidableEq Clock] (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (i : Fin P.size) (hn : i.1 + 1 < P.size) (c d : Clock) (b m : Marker)
    (a : NNReal) (φ : Formula Var) (hcd : c ≠ d)
    (h : UnboundedClocked.Node.holds σ P α ⟨i.1,by omega⟩ (UnboundedClocked.upperAlwaysCheck c d b m a φ)) :
    let β := ((ClockResetSet.singleton c a).union
      (ClockResetSet.singleton d 0)).apply
        (ClockResetSet.elapse α (STLTableau.Judgement.duration P i))
    m = (P.interval ⟨i.1+1,hn⟩).leftBoundary ∧ (β d : ℝ) = 0 ∧
      (0 : ℝ) <[Marker.imp m m] (β c : ℝ) := by
  have hi := i.isLt
  simp only [UnboundedClocked.upperAlwaysCheck, UnboundedClocked.Node.holds, dif_pos hi, dif_pos hn] at h
  exact ⟨h.2.2.2.symm, check_successor_numeric _ c d a m hcd⟩

/-- The check branch of the `↑` form of `◇` with bounded timing gives
the next left marker. The two resets give the numeric conditions. -/
theorem finite_upperEventually_check_conditions [DecidableEq Clock] (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (i : Fin P.size) (hn : i.1 + 1 < P.size) (c d : Clock) (b m : Marker)
    (I : BoundedTimeInterval) (φ : Formula Var) (hcd : c ≠ d)
    (h : STLTableau.satisfies σ P α ⟨i.1,by omega⟩ (STLTableau.ExpansionRule.upperEventually_check c d b m I φ)) :
    let β := ((ClockResetSet.singleton c (⟨I.lower,I.lower_nonnegative⟩ : NNReal)).union
      (ClockResetSet.singleton d 0)).apply
        (ClockResetSet.elapse α (STLTableau.Judgement.duration P i))
    m = (P.interval ⟨i.1+1,hn⟩).leftBoundary ∧ (β d : ℝ) = 0 ∧
      (0 : ℝ) <[Marker.imp m m] (β c : ℝ) := by
  have hi := i.isLt
  simp only [STLTableau.ExpansionRule.upperEventually_check, STLTableau.satisfies, dif_pos hi, dif_pos hn] at h
  exact ⟨h.2.2.2.symm, check_successor_numeric _ c d (⟨I.lower,I.lower_nonnegative⟩ : NNReal) m hcd⟩

/-- The check branch of the `↑` form of `◇` with unbounded timing gives
the next left marker. The two resets give the numeric conditions. -/
theorem unbounded_upperEventually_check_conditions [DecidableEq Clock] (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (i : Fin P.size) (hn : i.1 + 1 < P.size) (c d : Clock) (b m : Marker)
    (a : NNReal) (φ : Formula Var) (hcd : c ≠ d)
    (h : UnboundedClocked.Node.holds σ P α ⟨i.1,by omega⟩ (UnboundedClocked.upperEventuallyCheck c d b m a φ)) :
    let β := ((ClockResetSet.singleton c a).union
      (ClockResetSet.singleton d 0)).apply
        (ClockResetSet.elapse α (STLTableau.Judgement.duration P i))
    m = (P.interval ⟨i.1+1,hn⟩).leftBoundary ∧ (β d : ℝ) = 0 ∧
      (0 : ℝ) <[Marker.imp m m] (β c : ℝ) := by
  have hi := i.isLt
  simp only [UnboundedClocked.upperEventuallyCheck, UnboundedClocked.Node.holds, dif_pos hi, dif_pos hn] at h
  exact ⟨h.2.2.2.symm, check_successor_numeric _ c d a m hcd⟩

/-- Apply the mixed boundary lemma at a literal defer successor without
supplying either numeric comparison: adjacency and the actual zero reset
establish them. The successor's type test supplies precisely this left marker
in each of the four concrete defer-schema lemmas above. -/
theorem defer_successor_boundary_merge [DecidableEq Clock] (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (i : Fin P.size) (hn : i.1 + 1 < P.size) (c d : Clock) (b : Marker)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) (hcd : c ≠ d) :
    let ℓ := (P.interval ⟨i.1+1,hn⟩).leftBoundary
    let β := (ClockResetSet.singleton d 0).apply
      (ClockResetSet.elapse α (STLTableau.Judgement.duration P i))
    Section3.Judgement.holds σ P β ⟨i.1+1,by omega⟩
      (.conj (.predicate (.bounded c d b (¬ₘ ℓ) kind I φ))
        (.predicate (.plain (timedFormula kind I φ)))) ↔
    Section3.Judgement.holds σ P β ⟨i.1+1,by omega⟩
      (.predicate (.upper c b kind I φ)) := by
  have hnum := defer_successor_numeric σ P α i hn c d b hcd
  exact boundary_merge_at σ P _ _ c d b _ kind I φ hnum.1 (by intros; rfl) hnum.2

/-- The paired-reset check successor also admits the mixed merger with no
manually supplied numeric side conditions. The value a is the branch's original
lower-endpoint reset value; the proof requires only its actual NNReal type. -/
theorem check_successor_boundary_merge [DecidableEq Clock] (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (i : Fin P.size) (hn : i.1 + 1 < P.size) (c d : Clock) (a : NNReal)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) (hcd : c ≠ d) :
    let ℓ := (P.interval ⟨i.1+1,hn⟩).leftBoundary
    let β := ((ClockResetSet.singleton c a).union (ClockResetSet.singleton d 0)).apply
      (ClockResetSet.elapse α (STLTableau.Judgement.duration P i))
    Section3.Judgement.holds σ P β ⟨i.1+1,by omega⟩
      (.conj (.predicate (.bounded c d ℓ (¬ₘ ℓ) kind I φ))
        (.predicate (.plain (timedFormula kind I φ)))) ↔
    Section3.Judgement.holds σ P β ⟨i.1+1,by omega⟩
      (.predicate (.upper c ℓ kind I φ)) := by
  have hnum := check_successor_numeric
    (ClockResetSet.elapse α (STLTableau.Judgement.duration P i))
    c d a (P.interval ⟨i.1+1,hn⟩).leftBoundary hcd
  exact boundary_merge_at σ P _ _ c d _ _ kind I φ hnum.1 (by intros; rfl) hnum.2

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness.BoundaryInvariant
open Section3
open scoped STL
variable {Clock Var : Type*}

/-- Boundary instance inside the inherited reset scope. Right-zero is needed
by the semantic merger, but is unnecessary for this numeric implication. -/
theorem boundary_numeric_under_reset (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) (R : ClockResetSet Clock)
    (c d : Clock) (b ℓ : Marker) (kind : TemporalKind) (I : TimeInterval)
    (φ : Formula Var)
    (h : Section3.Judgement.EvaluatedNumeric σ P α k
      (.reset R (.predicate (.bounded c d b (¬ₘ ℓ) kind I φ)))) :
    Section3.Judgement.EvaluatedNumeric σ P α k
      (.reset R (.predicate (.upper c b kind I φ))) := by
  intro hk
  exact numeric_bounded_to_upper _ (R.apply α) c d b (¬ₘ ℓ) kind I φ
    (P.nonempty _) (h hk)

/-- Full boundary invariant under those same actual inherited resets. -/
theorem boundary_invariant_under_reset (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) (R : ClockResetSet Clock)
    (c d : Clock) (b ℓ : Marker) (kind : TemporalKind) (I : TimeInterval)
    (φ : Formula Var)
    (h : Section3.Judgement.EvaluatedInvariant σ P α k
      (.reset R (.predicate (.bounded c d b (¬ₘ ℓ) kind I φ)))) :
    Section3.Judgement.EvaluatedInvariant σ P α k
      (.reset R (.predicate (.upper c b kind I φ))) := by
  intro hk
  exact invariant_bounded_to_upper σ P (R.apply α) k hk c d b (¬ₘ ℓ) kind I φ (h hk)

/-- Actual state-form boundary rewrite preserves the numeric invariant of
every local under the unchanged state reset map. This is invariant preservation;
semantic equivalence and membership conditions for the unclocked predicate are separate
obligations. -/
theorem replace_boundary_numeric (S : Section3.StateForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (c d : Clock) (b ℓ : Marker) (kind : TemporalKind) (I : TimeInterval)
    (φ : Formula Var)
    (hp : Local.predicate (.bounded c d b (¬ₘ ℓ) kind I φ) ∈ S.locals)
    (hS : S.EvaluatedNumeric σ P α k) :
    (S.replacePredicatePair (.bounded c d b (¬ₘ ℓ) kind I φ)
      (.plain (timedFormula kind I φ)) (.upper c b kind I φ)).EvaluatedNumeric σ P α k := by
  intro l hl
  rcases hl with ⟨hl,_⟩ | hl
  · exact hS l hl
  · have he : l = .predicate (.upper c b kind I φ) := hl
    subst l
    intro hk
    exact numeric_bounded_to_upper _ (S.resets.apply α) c d b (¬ₘ ℓ) kind I φ
      (P.nonempty _) (hS (.predicate _) hp hk)

/-- The same actual boundary rewrite retains full invariants, including every
eventuality clause for no past satisfaction, inside the state's original reset scope. -/
theorem replace_boundary_invariant (S : Section3.StateForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (c d : Clock) (b ℓ : Marker) (kind : TemporalKind) (I : TimeInterval)
    (φ : Formula Var)
    (hp : Local.predicate (.bounded c d b (¬ₘ ℓ) kind I φ) ∈ S.locals)
    (hS : S.EvaluatedInvariant σ P α k) :
    (S.replacePredicatePair (.bounded c d b (¬ₘ ℓ) kind I φ)
      (.plain (timedFormula kind I φ)) (.upper c b kind I φ)).EvaluatedInvariant σ P α k := by
  apply Section3.StateForm.replacePredicatePair_invariant S _ _ _ σ P α k hS
  intro hk
  exact invariant_bounded_to_upper σ P (S.resets.apply α) k hk c d b (¬ₘ ℓ) kind I φ
    (hS (.predicate _) hp hk)

end STLTableau.Section4.Finiteness.BoundaryInvariant

namespace STLTableau.Section4.Finiteness.BoundaryGuardScope
open Section3
variable {Clock Var : Type*}

theorem absent_restrict (R : ClockResetSet Clock) (A : Set Clock) (c : Clock)
    (hc : c ∉ R.clocks) : c ∉ (Finiteness.LocalResetSupport.restrictResets R A).clocks := by
  rw [Finiteness.LocalResetSupport.restrictResets_clocks]
  exact fun h => hc h.1

theorem absent_union_singleton [DecidableEq Clock] (S : ClockResetSet Clock)
    (c d : Clock) (v : NNReal) (hcd : c ≠ d) (hS : c ∉ S.clocks) :
    c ∉ (S.union (ClockResetSet.singleton d v)).clocks :=
  absent_union S _ c hS (by simpa only [ClockResetSet.clocks_singleton,Set.mem_singleton_iff] using hcd)

/-- Actual defer conditions discharge the strict-clock noncapture premise;
the exact inside-reset raw syntax is retained in the certificate. -/
theorem safe_defer_guard_under_reset [DecidableEq Clock]
    {Γ : MixedJ Clock Var} {F : Section3.TransitionForm Clock Var}
    (h : SafeNormalization Γ F) (S : ClockResetSet Clock) (c d : Clock)
    (m ℓ : Marker) (hcd : c ≠ d) (hS : c ∉ S.clocks)
    (hd : Disjoint ((ClockResetSet.singleton d 0).union S).clocks F.current.guardClocks) :
    SafeNormalization (.reset ((ClockResetSet.singleton d 0).union S)
      (withBoundaryGuard c (Marker.imp ℓ m) Γ))
      ((boundaryNormal c (Marker.imp ℓ m) F).underReset ((ClockResetSet.singleton d 0).union S)) :=
  safe_boundary_guard_under_reset h _ c _ hd (fun _ => defer_guard_absent S c d hcd hS)

/-- Check adds no new guard, so no condition excludes c from R. R may record
its actual c:=lowerEndpoint assignment, including a positive value. -/
theorem safe_check_guard_under_reset
    {Γ : MixedJ Clock Var} {F : Section3.TransitionForm Clock Var}
    (h : SafeNormalization Γ F) (R : ClockResetSet Clock) (c : Clock) (ℓ : Marker)
    (hd : Disjoint R.clocks F.current.guardClocks) :
    SafeNormalization (.reset R (withBoundaryGuard c (Marker.imp ℓ ℓ) Γ)) (F.underReset R) := by
  rw [check_guard_eq]
  exact .reset R h hd

end STLTableau.Section4.Finiteness.BoundaryGuardScope

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

theorem boundaryReplacement_syntax_subset [DecidableEq Clock] (required : Bool)
    (c d : Clock) (m ℓ : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (Γ : MixedJ Clock Var) :
    syntaxClocks (boundaryReplacementChild c m ℓ kind I φ Γ) ⊆
      syntaxClocks (boundaryReplacementInput required c d m ℓ kind I φ Γ) := by
  cases required <;> cases h : Marker.imp ℓ m <;>
    simp [boundaryReplacementChild,boundaryReplacementInput,withBoundaryGuard,h,syntaxClocks,Set.subset_def]
    <;> aesop

theorem boundaryReplacement_resetNames_subset [DecidableEq Clock] (required : Bool)
    (c d : Clock) (m ℓ : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (Γ : MixedJ Clock Var) :
    resetNames (boundaryReplacementChild c m ℓ kind I φ Γ) ⊆
      resetNames (boundaryReplacementInput required c d m ℓ kind I φ Γ) := by
  cases required <;> cases h : Marker.imp ℓ m <;>
    simp [boundaryReplacementChild,boundaryReplacementInput,withBoundaryGuard,h,resetNames]

theorem boundaryReplacement_freeClocks [DecidableEq Clock] (required : Bool)
    (c d : Clock) (m ℓ : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (Γ : MixedJ Clock Var) (hcd : c ≠ d) (hd : d ∉ Γ.freeClocks) :
    (boundaryReplacementInput required c d m ℓ kind I φ Γ).freeClocks =
      (boundaryReplacementChild c m ℓ kind I φ Γ).freeClocks := by
  ext x
  cases required <;> cases h : Marker.imp ℓ m <;>
    simp only [boundaryReplacementChild,boundaryReplacementInput,Bool.false_eq_true,
      eq_self,ite_false,ite_true,withBoundaryGuard,h,Section3.Judgement.freeClocks,
      ClockResetSet.clocks_singleton,Set.mem_sdiff,Set.mem_union,Set.mem_insert_iff,
      Set.mem_singleton_iff,Set.mem_empty_iff_false,or_false,false_or] <;> aesop

private theorem upper_support_subset_bounded (c d : Clock) (m ℓ : Marker)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) :
    syntaxClocks (.predicate (.upper c m kind I φ)) ⊆
      syntaxClocks (.predicate (.bounded c d m (¬ₘ ℓ) kind I φ)) := by
  exact Set.singleton_subset_iff.2 (Or.inl rfl)

/-- Privacy does not ban equal duplicate predicates, so excluding a remaining
copy of the selected bounded occurrence is necessary here. -/
theorem boundaryReplacement_private [DecidableEq Clock] (required : Bool)
    (c d : Clock) (m ℓ : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (Γ : MixedJ Clock Var)
    (hprivate : privateRawCurrent (boundaryReplacementInput required c d m ℓ kind I φ Γ))
    (hduplicate : .bounded c d m (¬ₘ ℓ) kind I φ ∉ Γ.currentPredicates) :
    privateRawCurrent (boundaryReplacementChild c m ℓ kind I φ Γ) := by
  have hbound : .bounded c d m (¬ₘ ℓ) kind I φ ∈
      (boundaryReplacementInput required c d m ℓ kind I φ Γ).currentPredicates := by
    cases required <;> simp [boundaryReplacementInput,Section3.Judgement.currentPredicates]
  have hcontext : Γ.currentPredicates ⊆
      (boundaryReplacementInput required c d m ℓ kind I φ Γ).currentPredicates := by
    intro p hp
    cases required <;> simp [boundaryReplacementInput,Section3.Judgement.currentPredicates,hp]
  intro p hp q hq hpq
  rw [boundaryReplacement_child_predicates] at hp hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact False.elim (hpq (hp.trans hq.symm))
  · have hd := hprivate _ hbound q (hcontext hq) (fun he => hduplicate (he ▸ hq))
    exact hd.mono (hp ▸ upper_support_subset_bounded c d m ℓ kind I φ) Set.Subset.rfl
  · have hd := hprivate p (hcontext hp) _ hbound (fun he => hduplicate (he ▸ hp))
    exact hd.mono Set.Subset.rfl (hq ▸ upper_support_subset_bounded c d m ℓ kind I φ)
  · exact hprivate p (hcontext hp) q (hcontext hq) hpq

/-- Source-to-next separation is inherited by the upper replacement. -/
theorem boundaryReplacement_source_next_disjoint [DecidableEq Clock] (required : Bool)
    (c d : Clock) (m ℓ : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (Γ : MixedJ Clock Var)
    (h : Disjoint (syntaxClocks (.predicate (.bounded c d m (¬ₘ ℓ) kind I φ)))
      (nextSyntaxClocks (boundaryReplacementInput required c d m ℓ kind I φ Γ))) :
    Disjoint (syntaxClocks (.predicate (.upper c m kind I φ)))
      (nextSyntaxClocks (boundaryReplacementChild c m ℓ kind I φ Γ)) := by
  rw [boundaryReplacement_nextSyntaxClocks required c d m ℓ kind I φ Γ]
  exact h.mono_left (upper_support_subset_bounded c d m ℓ kind I φ)

/-- The two literal syntax definitions are precisely the existing required
and optional constructors, with unchanged full and erased outputs. -/
noncomputable def Resolve.boundaryReplacement [DecidableEq Clock] (required : Bool)
    {c d : Clock} {m ℓ : Marker} {kind : TemporalKind} {I : TimeInterval} {φ : Formula Var}
    {Γ H A : MixedJ Clock Var} (hf : FrozenByUpper c d m ℓ kind I φ)
    (hd : d ∉ Γ.freeClocks) (D : Resolve (boundaryReplacementChild c m ℓ kind I φ Γ) H A) :
    Resolve (boundaryReplacementInput required c d m ℓ kind I φ Γ) H A := by
  cases required with
  | false => exact .boundaryOptional hf hd D
  | true => exact .boundaryRequired hf hd D

end STLTableau.Section4.Finiteness
