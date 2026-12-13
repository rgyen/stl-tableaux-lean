/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Finiteness.Derivation.BoundaryReplacementSupport
import STLTableaux.Finiteness.Derivation.BoundaryRuleConditions

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

/-- On the fixed signal where the current unclocked predicate is true, optional
extension preserves satisfaction in both directions. No path equivalence on
all signals is asserted. -/
theorem boundary_extension_iff_of_plain (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) (R : ClockResetSet Clock)
    (c d : Clock) (m ℓ : Marker) (kind : TemporalKind) (I : TimeInterval)
    (φ : Formula Var) (hd : (R.apply α d : ℝ) = 0)
    (hm : ∀ hk : k.1 < P.size, ℓ = (P.interval ⟨k.1,hk⟩).leftBoundary)
    (hc : (0 : ℝ) <[Marker.imp ℓ m] (R.apply α c : ℝ))
    (hplain : Judgement.holds σ P α k (.predicate (.plain (timedFormula kind I φ)))) :
    Judgement.holds σ P α k
      (.reset R (.predicate (.bounded c d m (¬ₘ ℓ) kind I φ))) ↔
    Judgement.holds σ P α k (.reset R (.predicate (.upper c m kind I φ))) := by
  have hp : Judgement.holds σ P (R.apply α) k
      (.predicate (.plain (timedFormula kind I φ))) := by
    exact (Judgement.holds_congr_of_agree (Ψ := .predicate (.plain (timedFormula kind I φ)))
      (by intro c hc; exact False.elim hc) σ P k).1 hplain
  exact (and_iff_left hp).symm.trans
    (boundary_merge_under_reset σ P α k R c d m ℓ kind I φ hd hm hc)

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

/-- The literal defer reset sets its right endpoint to zero and leaves the
old left clock unchanged; the boundary comparison is derived, not supplied. -/
theorem defer_successor_numeric [DecidableEq Clock] (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (i : Fin P.size) (hn : i.1 + 1 < P.size) (c d : Clock) (b : Marker)
    (hcd : c ≠ d) :
    let β := (ClockResetSet.singleton d 0).apply
      (ClockResetSet.elapse α (STLTableau.Judgement.duration P i))
    (β d : ℝ) = 0 ∧
      (0 : ℝ) <[Marker.imp (P.interval ⟨i.1+1,hn⟩).leftBoundary b] (β c : ℝ) := by
  dsimp only
  constructor
  · simp
  · rw [ClockResetSet.apply_singleton_of_ne 0 _ hcd]
    exact boundary_comparison_after_elapse σ P α i hn c b

/-- A check branch resets c to the lower endpoint and d to zero. Its retained
left marker is the successor marker itself, so no strict comparison remains. -/
theorem check_successor_numeric [DecidableEq Clock] (α : ClockValuation Clock)
    (c d : Clock) (a : NNReal) (m : Marker) (hcd : c ≠ d) :
    let β := ((ClockResetSet.singleton c a).union (ClockResetSet.singleton d 0)).apply α
    (β d : ℝ) = 0 ∧ (0 : ℝ) <[Marker.imp m m] (β c : ℝ) := by
  dsimp only
  have hdc : d ≠ c := Ne.symm hcd
  have hd : ((ClockResetSet.singleton c a).union (ClockResetSet.singleton d 0)).apply α d = 0 := by
    simp only [ClockResetSet.apply, ClockResetSet.union, ClockResetSet.singleton, hdc,
      if_false, if_true]
  have hc : ((ClockResetSet.singleton c a).union (ClockResetSet.singleton d 0)).apply α c = a := by
    simp only [ClockResetSet.apply, ClockResetSet.union, ClockResetSet.singleton, if_true]
  rw [hd, hc]
  cases m <;> simp [Marker.imp]

/-- The defer branches of the `↑` form share a next judgement. Its reset and
marker give the zero right clock, left marker, and clock comparison. -/
theorem defer_next_body_conditions [DecidableEq Clock] (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (i : Fin P.size) (hn : i.1 + 1 < P.size) (c d : Clock) (b m : Marker)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) (hcd : c ≠ d)
    (h : Section3.Judgement.holds σ P α ⟨i.1,by omega⟩
      (.next (.reset (ClockResetSet.singleton d 0)
        (.conj (.predicate (.bounded c d b (¬ₘ m) kind I φ)) (.marker m))))) :
    let β := (ClockResetSet.singleton d 0).apply
      (ClockResetSet.elapse α (STLTableau.Judgement.duration P i))
    m = (P.interval ⟨i.1+1,hn⟩).leftBoundary ∧ (β d : ℝ) = 0 ∧
      (0 : ℝ) <[Marker.imp m b] (β c : ℝ) := by
  have hi : i.1 < P.size := i.isLt
  simp only [Section3.Judgement.holds, dif_pos hi, dif_pos hn] at h
  dsimp only
  refine ⟨h.2.symm, ?_⟩
  rw [← h.2]
  exact defer_successor_numeric σ P α i hn c d b hcd

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness.BoundaryGuardScope
open Section3
variable {Clock Var : Type*}

theorem absent_union (R S : ClockResetSet Clock) (c : Clock)
    (hR : c ∉ R.clocks) (hS : c ∉ S.clocks) : c ∉ (R.union S).clocks := by
  rw [ClockResetSet.clocks_union]
  exact fun h => h.elim hR hS

theorem absent_singleton_union [DecidableEq Clock] (S : ClockResetSet Clock)
    (c d : Clock) (v : NNReal) (hcd : c ≠ d) (hS : c ∉ S.clocks) :
    c ∉ ((ClockResetSet.singleton d v).union S).clocks :=
  absent_union _ S c (by simpa only [ClockResetSet.clocks_singleton,Set.mem_singleton_iff] using hcd) hS

/-- The actual defer map changes d but cannot change the guarded left c. -/
theorem defer_guard_absent [DecidableEq Clock] (S : ClockResetSet Clock)
    (c d : Clock) (hcd : c ≠ d) (hS : c ∉ S.clocks) :
    c ∉ ((ClockResetSet.singleton d 0).union S).clocks :=
  absent_singleton_union S c d 0 hcd hS

@[simp] theorem check_imp_self (ℓ : Marker) : Marker.imp ℓ ℓ = Marker.closed := by cases ℓ <;> rfl

/-- Check uses m=ℓ, so it adds no guard, even if the left clock was reset to a>0. -/
@[simp] theorem check_guard_eq (c : Clock) (ℓ : Marker) (Γ : MixedJ Clock Var) :
    withBoundaryGuard c (Marker.imp ℓ ℓ) Γ = Γ := by
  rw [check_imp_self]
  rfl

/-- Exact normal form of withBoundaryGuard: the strict case adds a current
unary guard before the existing reset scope of F. -/
def boundaryNormal (c : Clock) (b : Marker) (F : Section3.TransitionForm Clock Var) :
    Section3.TransitionForm Clock Var :=
  match b with
  | .closed => F
  | .open => (Section3.TransitionForm.ofState (Section3.StateForm.ofGuard ⟨c,.gt,0⟩)).union F

private theorem pure_guard_compatible (c : Clock) (F : Section3.TransitionForm Clock Var) :
    (Section3.TransitionForm.ofState (Section3.StateForm.ofGuard ⟨c,.gt,0⟩)).UnionCompatible F := by
  apply Section3.TransitionForm.unionCompatible_of_captureFree
  · intro x a b ha
    cases ha
  · simp [Section3.TransitionForm.ofState,Section3.StateForm.ofGuard,
      Section3.TransitionForm.bodyFreeClocks,Section3.StateForm.localClocks]
  · apply Set.disjoint_left.2
    rintro x ⟨v,hv⟩ _
    cases hv
  · intro N M hn; cases hn
  · intro N M hn; cases hn
  · intro N M hn; cases hn

theorem safe_boundary_guard {Γ : MixedJ Clock Var} {F : Section3.TransitionForm Clock Var}
    (h : SafeNormalization Γ F) (c : Clock) (b : Marker) :
    SafeNormalization (withBoundaryGuard c b Γ) (boundaryNormal c b F) := by
  cases b with
  | closed => exact h
  | «open» => exact .conj (.clock c .gt 0) h (pure_guard_compatible c F)

/-- Precise scope condition: only the open marker needs the new clock absent
from R; already existing current guards have their own explicit support test. -/
theorem safe_boundary_guard_under_reset
    {Γ : MixedJ Clock Var} {F : Section3.TransitionForm Clock Var}
    (h : SafeNormalization Γ F) (R : ClockResetSet Clock) (c : Clock) (b : Marker)
    (hd : Disjoint R.clocks F.current.guardClocks)
    (hc : b = Marker.open → c ∉ R.clocks) :
    SafeNormalization (.reset R (withBoundaryGuard c b Γ)) ((boundaryNormal c b F).underReset R) := by
  apply SafeNormalization.reset R (safe_boundary_guard h c b)
  cases b with
  | closed => exact hd
  | «open» =>
    apply Set.disjoint_left.2
    intro x hx hguard
    obtain ⟨g,hg,hgx⟩ := hguard
    change g ∈ ({⟨c,.gt,0⟩} : Set (Guard Clock)) ∪ F.current.guards at hg
    rcases hg with hg | hg
    · have he : g = ⟨c,.gt,0⟩ := hg
      subst g
      have hcx : c = x := hgx
      exact hc rfl (hcx.symm ▸ hx)
    · exact Set.disjoint_left.1 hd hx ⟨g,hg,hgx⟩

end STLTableau.Section4.Finiteness.BoundaryGuardScope

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

@[simp] theorem boundaryGuard_nextPrivate (c : Clock) (b : Marker) (Γ : MixedJ Clock Var) :
    NextPrivate (withBoundaryGuard c b Γ) ↔ NextPrivate Γ := by
  cases b <;> simp [withBoundaryGuard,NextPrivate]

@[simp] theorem boundaryGuard_nextSyntaxClocks (c : Clock) (b : Marker) (Γ : MixedJ Clock Var) :
    nextSyntaxClocks (withBoundaryGuard c b Γ) = nextSyntaxClocks Γ := by
  cases b <;> simp [withBoundaryGuard,nextSyntaxClocks]

@[simp] theorem boundaryReplacement_nextPrivate [DecidableEq Clock] (required : Bool)
    (c d : Clock) (m ℓ : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (Γ : MixedJ Clock Var) :
    NextPrivate (boundaryReplacementChild c m ℓ kind I φ Γ) ↔
      NextPrivate (boundaryReplacementInput required c d m ℓ kind I φ Γ) := by
  cases required <;> simp [boundaryReplacementChild,boundaryReplacementInput,NextPrivate]

@[simp] theorem boundaryReplacement_nextSyntaxClocks [DecidableEq Clock] (required : Bool)
    (c d : Clock) (m ℓ : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (Γ : MixedJ Clock Var) :
    nextSyntaxClocks (boundaryReplacementChild c m ℓ kind I φ Γ) =
      nextSyntaxClocks (boundaryReplacementInput required c d m ℓ kind I φ Γ) := by
  cases required <;> simp [boundaryReplacementChild,boundaryReplacementInput,nextSyntaxClocks]

end STLTableau.Section4.Finiteness
