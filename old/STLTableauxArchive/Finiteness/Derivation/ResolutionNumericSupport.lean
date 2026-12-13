/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Finiteness.Derivation.DerivationNormalizationSoundness
import STLTableaux.Finiteness.Derivation.DerivationNumeric

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

/-- Unconditional backward recovery of guards, resets, markers and next
non-predicate requirements. It needs no rule invariant, temporal truth or
assumed boundary comparison. This is the first independent ingredient for
future initial-path numeric propagation. -/
theorem Resolve.nonPredicate_recover [DecidableEq Clock] {J H A : MixedJ Clock Var}
    (D : Resolve J H A) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hs : Judgement.nonPredicateHolds σ P α k A) :
    Judgement.nonPredicateHolds σ P α k J ∧ Judgement.nonPredicateHolds σ P α k H := by
  induction D generalizing α with
  | leaf h => exact ⟨hs,hs⟩
  | conj D E ih ig =>
      obtain ⟨hJ,hH⟩ := ih α hs.1
      obtain ⟨hK,hG⟩ := ig α hs.2
      exact ⟨⟨hJ,hK⟩,⟨hH,hG⟩⟩
  | reset R D ih => exact ih (R.apply α) hs
  | structural h D ih =>
      obtain ⟨hK,hH⟩ := ih α hs
      exact ⟨(h.nonPredicate_iff σ P α k).2 hK,hH⟩
  | expandCtx hb hn hf D ih =>
      obtain ⟨hBG,hH⟩ := ih α hs
      exact ⟨⟨trivial,hBG.2⟩,⟨trivial,hH⟩⟩
  | expandSolo hb hn hf D ih =>
      obtain ⟨_,hH⟩ := ih α hs
      exact ⟨trivial,⟨trivial,hH⟩⟩
  | @boundaryRequired c d m ℓ kind I φ Γ H A frozen hdΓ D ih =>
      obtain ⟨hU,hH⟩ := ih α hs
      obtain ⟨_,hΓ⟩ := (withBoundaryGuard_nonPredicate σ P α k _ _ _).1 hU.2.2
      have hreset := (nonPredicate_unused_singleton_reset σ P α k d 0 Γ hdΓ).2 hΓ
      exact ⟨⟨⟨trivial,trivial⟩,hU.2.1,hreset⟩,hH⟩
  | @boundaryOptional c d m ℓ kind I φ Γ H A frozen hdΓ D ih =>
      obtain ⟨hU,hH⟩ := ih α hs
      obtain ⟨_,hΓ⟩ := (withBoundaryGuard_nonPredicate σ P α k _ _ _).1 hU.2.2
      have hreset := (nonPredicate_unused_singleton_reset σ P α k d 0 Γ hdΓ).2 hΓ
      exact ⟨⟨trivial,hU.2.1,hreset⟩,hH⟩
  | unusedReset d v hdJ hdH D ih =>
      obtain ⟨hJ,hH⟩ := ih α hs
      exact ⟨(nonPredicate_unused_singleton_reset σ P α k d v _ hdJ).2 hJ,hH⟩

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

/-- All ordinary source numeric obligations, evaluated under their actual
reset ancestors. Boundary comparisons are supplied by actual child guards. -/
def Resolve.NumericOccurrences [DecidableEq Clock] {J H A : MixedJ Clock Var}
    (D : Resolve J H A) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) : Prop :=
  match D with
  | .leaf _ => True
  | .conj D E => D.NumericOccurrences σ P α k ∧ E.NumericOccurrences σ P α k
  | .reset R D => D.NumericOccurrences σ P (R.apply α) k
  | .structural _ D => D.NumericOccurrences σ P α k
  | @Resolve.expandCtx _ _ _ p _ _ _ _ _ _ _ D =>
      (∀ hk : k.1 < P.size, p.Numeric (P.interval ⟨k.1,hk⟩) α) ∧
        D.NumericOccurrences σ P α k
  | @Resolve.expandSolo _ _ _ p _ _ _ _ _ _ D =>
      (∀ hk : k.1 < P.size, p.Numeric (P.interval ⟨k.1,hk⟩) α) ∧
        D.NumericOccurrences σ P α k
  | .boundaryRequired _ _ D => D.NumericOccurrences σ P α k
  | .boundaryOptional _ _ D => D.NumericOccurrences σ P α k
  | .unusedReset _ _ _ _ D => D.NumericOccurrences σ P α k

private theorem boundary_child_numeric [DecidableEq Clock]
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (c d : Clock) (m ℓ : Marker) (kind : TemporalKind) (I : TimeInterval)
    (φ : Formula Var) (Γ : MixedJ Clock Var) (hcd : c ≠ d) (hdΓ : d ∉ Γ.freeClocks)
    (hp : Judgement.EvaluatedNumeric σ P ((ClockResetSet.singleton d 0).apply α) k
      (.predicate (.bounded c d m (¬ₘ ℓ) kind I φ)))
    (hΓ : Judgement.EvaluatedNumeric σ P ((ClockResetSet.singleton d 0).apply α) k Γ) :
    Judgement.EvaluatedNumeric σ P α k (.conj (.predicate (.upper c m kind I φ))
      (.conj (.marker ℓ) (withBoundaryGuard c (Marker.imp ℓ m) Γ))) := by
  have hupper : Judgement.EvaluatedNumeric σ P ((ClockResetSet.singleton d 0).apply α) k
      (.predicate (.upper c m kind I φ)) := by
    intro hk
    exact BoundaryInvariant.numeric_bounded_to_upper _ _ c d m (¬ₘ ℓ) kind I φ
      (P.nonempty _) (hp hk)
  have hupper' : Judgement.EvaluatedNumeric σ P α k
      (.predicate (.upper c m kind I φ)) :=
    (numeric_unused_singleton_reset σ P α k d 0 _ (by
      simp only [Section3.Judgement.freeClocks, Set.mem_singleton_iff]
      exact Ne.symm hcd)).1 hupper
  exact ⟨hupper',trivial,(withBoundaryGuard_numeric σ P α k _ _ _).2
    ((numeric_unused_singleton_reset σ P α k d 0 Γ hdΓ).1 hΓ)⟩

/-- Input numeric information and satisfied non-predicate leaves derive all
ordinary occurrence obligations and both outputs' numeric invariants. -/
theorem Resolve.numeric_occurrences_and_outputs [DecidableEq Clock]
    {J H A : MixedJ Clock Var} (D : Resolve J H A) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (hi : Judgement.EvaluatedNumeric σ P α k J)
    (hs : Judgement.nonPredicateHolds σ P α k A) :
    D.NumericOccurrences σ P α k ∧ Judgement.EvaluatedNumeric σ P α k H ∧
      Judgement.EvaluatedNumeric σ P α k A := by
  induction D generalizing α with
  | leaf h => exact ⟨trivial,hi,hi⟩
  | conj D E ih ig =>
      obtain ⟨hD,hH,hA⟩ := ih α hi.1 hs.1
      obtain ⟨hE,hG,hB⟩ := ig α hi.2 hs.2
      exact ⟨⟨hD,hE⟩,⟨hH,hG⟩,⟨hA,hB⟩⟩
  | reset R D ih => exact ih (R.apply α) hi hs
  | structural h D ih => exact ih α ((h.numeric_iff σ P α k).1 hi) hs
  | expandCtx hb hn hf D ih =>
      have hchild := (D.nonPredicate_recover σ P α k hs).1
      have hB := hb.numeric_preserves σ P α k hi.1 hchild.1
      obtain ⟨hD,hH,hA⟩ := ih α ⟨hB,hi.2⟩ hs
      exact ⟨⟨hi.1,hD⟩,⟨hi.1,hH⟩,hA⟩
  | expandSolo hb hn hf D ih =>
      have hchild := (D.nonPredicate_recover σ P α k hs).1
      have hB := hb.numeric_preserves σ P α k hi hchild
      obtain ⟨hD,hH,hA⟩ := ih α hB hs
      exact ⟨⟨hi,hD⟩,⟨hi,hH⟩,hA⟩
  | boundaryRequired frozen hdΓ D ih =>
      exact ih α (boundary_child_numeric σ P α k _ _ _ _ _ _ _ _
        frozen.distinct hdΓ hi.1.1 hi.2.2) hs
  | boundaryOptional frozen hdΓ D ih =>
      exact ih α (boundary_child_numeric σ P α k _ _ _ _ _ _ _ _
        frozen.distinct hdΓ hi.1 hi.2.2) hs
  | unusedReset d v hdJ hdH D ih =>
      exact ih α ((numeric_unused_singleton_reset σ P α k d v _ hdJ).1 hi) hs

/-- Numeric-only occurrence recovery, kept separate from its forward derivation. -/
theorem Resolve.recover_of_numericOccurrences [DecidableEq Clock] {J H A : MixedJ Clock Var}
    (D : Resolve J H A) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hi : D.NumericOccurrences σ P α k) (hs : Judgement.holds σ P α k A) :
    Judgement.holds σ P α k J ∧ Judgement.holds σ P α k H := by
  induction D generalizing α with
  | leaf h => exact ⟨hs,hs⟩
  | conj D E ih ig =>
      obtain ⟨hJ,hH⟩ := ih α hi.1 hs.1
      obtain ⟨hK,hG⟩ := ig α hi.2 hs.2
      exact ⟨⟨hJ,hK⟩,⟨hH,hG⟩⟩
  | reset R D ih => exact ih (R.apply α) hi hs
  | structural h D ih =>
      obtain ⟨hK,hH⟩ := ih α hi hs
      exact ⟨(h.holds_iff σ P α k).2 hK,hH⟩
  | expandCtx hb hn hf D ih =>
      obtain ⟨hBG,hH⟩ := ih α hi.2 hs
      have hp := hb.numeric_sound σ P α k hi.1 hBG.1
      exact ⟨⟨hp,hBG.2⟩,⟨hp,hH⟩⟩
  | expandSolo hb hn hf D ih =>
      obtain ⟨hB,hH⟩ := ih α hi.2 hs
      have hp := hb.numeric_sound σ P α k hi.1 hB
      exact ⟨hp,⟨hp,hH⟩⟩
  | boundaryRequired frozen hdΓ D ih =>
      obtain ⟨hU,hH⟩ := ih α hi hs
      obtain ⟨hc,hΓ⟩ := (withBoundaryGuard_holds σ P α k _ _ _).1 hU.2.2
      exact ⟨recover_boundary_input σ P α k _ _ _ _ _ _ _ _
        frozen.distinct hdΓ hc ⟨hU.1,hU.2.1,hΓ⟩,hH⟩
  | boundaryOptional frozen hdΓ D ih =>
      obtain ⟨hU,hH⟩ := ih α hi hs
      obtain ⟨hc,hΓ⟩ := (withBoundaryGuard_holds σ P α k _ _ _).1 hU.2.2
      have hraw := recover_boundary_input σ P α k _ _ _ _ _ _ _ _
        frozen.distinct hdΓ hc ⟨hU.1,hU.2.1,hΓ⟩
      exact ⟨⟨hraw.1.1,hraw.2⟩,hH⟩
  | unusedReset d v hdJ hdH D ih =>
      obtain ⟨hJ,hH⟩ := ih α hi hs
      exact ⟨(unused_singleton_reset σ P α k d v _ hdJ).2 hJ,hH⟩

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}
namespace SafeNormalization

private theorem reset_ext {R S : ClockResetSet Clock} (h : R.value = S.value) : R = S := by
  cases R
  cases S
  cases h
  rfl

/-- Splitting the actual paired check reset into two singleton scopes leaves
its normalized transition form identical when the two clock names differ. -/
theorem underReset_pair [DecidableEq Clock] (F : Section3.TransitionForm Clock Var)
    (c d : Clock) (a : NNReal) (hcd : c ≠ d) :
    (F.underReset (ClockResetSet.singleton d 0)).underReset (ClockResetSet.singleton c a) =
      F.underReset ((ClockResetSet.singleton c a).union (ClockResetSet.singleton d 0)) := by
  apply congrArg₂ Section3.TransitionForm.mk
  · apply Section3.StateForm.ext_components
    · rfl
    · apply reset_ext
      funext x
      change ((F.current.resets.union (ClockResetSet.singleton d 0)).union
        (ClockResetSet.singleton c a)).value x =
        (F.current.resets.union ((ClockResetSet.singleton c a).union
          (ClockResetSet.singleton d 0))).value x
      cases hx : F.current.resets.value x with
      | some v => simp only [ClockResetSet.union,hx]
      | none =>
        simp only [ClockResetSet.union,hx]
        by_cases hxc : x = c
        · subst x
          simp only [ClockResetSet.singleton,if_true,if_neg hcd]
        · by_cases hxd : x = d
          · subst x
            simp only [ClockResetSet.singleton,if_true,if_neg hcd.symm]
          · simp only [ClockResetSet.singleton,if_neg hxc,if_neg hxd]
    · rfl
  · rfl

end SafeNormalization
end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

/-- Soundness follows from the expansion-rule soundness theorems. -/
theorem RawBranch.sound [DecidableEq Clock] {p : Predicate Clock Var} {B : MixedJ Clock Var}
    (h : RawBranch p B) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hi : ∀ hk : k.1 < P.size, p.Invariant σ P α k hk)
    (hs : Judgement.holds σ P α k B) : Judgement.holds σ P α k (.predicate p) := by
  cases h with
  | @finite p₀ R rule B₀ member =>
      apply (Judgement.holds_ofFinite σ P α k (.predicate p₀)).2
      apply STLTableau.rule_sound rule σ P α k
      · intro hk
        cases p₀ <;> exact hi hk
      · exact ⟨_, member, (Judgement.holds_ofFinite σ P α k _).1 hs⟩
  | @infinite p₀ Bs rule B₀ member =>
      apply (Judgement.holds_ofUnbounded σ P α k (.predicate p₀)).2
      apply UnboundedClocked.rule_sound rule σ P α k
      · intro hk
        cases p₀ <;> exact hi hk
      · exact ⟨_, member, (Judgement.holds_ofUnbounded σ P α k _).1 hs⟩
  | opening c m kind a φ =>
      have hp := (UnboundedClocked.opening_correct σ P α k c kind a φ).2
        ⟨m, (Judgement.holds_ofUnbounded σ P α k _).1 hs⟩
      exact (Judgement.holds_ofUnbounded σ P α k _).2 hp

/-- Evaluated rule occurrences belong in theorem
hypotheses, never in signal-independent resolution constructors. -/
def Resolve.Evaluated [DecidableEq Clock] {J H A : MixedJ Clock Var} (D : Resolve J H A)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) : Prop :=
  match D with
  | .leaf _ => True
  | .conj D E => D.Evaluated σ P α k ∧ E.Evaluated σ P α k
  | .reset R D => D.Evaluated σ P (R.apply α) k
  | .structural _ D => D.Evaluated σ P α k
  | @Resolve.expandCtx _ _ _ p _ _ _ _ _ _ _ D =>
      (∀ hk : k.1 < P.size, p.Invariant σ P α k hk) ∧ D.Evaluated σ P α k
  | @Resolve.expandSolo _ _ _ p _ _ _ _ _ _ D =>
      (∀ hk : k.1 < P.size, p.Invariant σ P α k hk) ∧ D.Evaluated σ P α k
  | .boundaryRequired _ _ D => D.Evaluated σ P α k
  | .boundaryOptional _ _ D => D.Evaluated σ P α k
  | .unusedReset _ _ _ _ D => D.Evaluated σ P α k

/-- Backward recovery from the tree's atomic/next leaves recovers both its
input and all retained source annotations. Rule occurrence invariants are
explicit theorem hypotheses; strict boundary comparisons are actual child guards.
No path invariant propagation is assumed or claimed here. -/
theorem Resolve.recover [DecidableEq Clock] {J H A : MixedJ Clock Var}
    (D : Resolve J H A) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hi : D.Evaluated σ P α k) (hs : Judgement.holds σ P α k A) :
    Judgement.holds σ P α k J ∧ Judgement.holds σ P α k H := by
  induction D generalizing α with
  | leaf h => exact ⟨hs,hs⟩
  | conj D E ih ig =>
      obtain ⟨hJ,hH⟩ := ih α hi.1 hs.1
      obtain ⟨hK,hG⟩ := ig α hi.2 hs.2
      exact ⟨⟨hJ,hK⟩,⟨hH,hG⟩⟩
  | reset R D ih => exact ih (R.apply α) hi hs
  | structural h D ih =>
      obtain ⟨hK,hH⟩ := ih α hi hs
      exact ⟨(h.holds_iff σ P α k).2 hK,hH⟩
  | expandCtx hb hn hf D ih =>
      obtain ⟨hBG,hH⟩ := ih α hi.2 hs
      have hp := hb.sound σ P α k hi.1 hBG.1
      exact ⟨⟨hp,hBG.2⟩,⟨hp,hH⟩⟩
  | expandSolo hb hn hf D ih =>
      obtain ⟨hB,hH⟩ := ih α hi.2 hs
      have hp := hb.sound σ P α k hi.1 hB
      exact ⟨hp,⟨hp,hH⟩⟩
  | boundaryRequired frozen hdΓ D ih =>
      obtain ⟨hU,hH⟩ := ih α hi hs
      obtain ⟨hc,hΓ⟩ := (withBoundaryGuard_holds σ P α k _ _ _).1 hU.2.2
      exact ⟨recover_boundary_input σ P α k _ _ _ _ _ _ _ _
        frozen.distinct hdΓ hc ⟨hU.1,hU.2.1,hΓ⟩,hH⟩
  | boundaryOptional frozen hdΓ D ih =>
      obtain ⟨hU,hH⟩ := ih α hi hs
      obtain ⟨hc,hΓ⟩ := (withBoundaryGuard_holds σ P α k _ _ _).1 hU.2.2
      have hraw := recover_boundary_input σ P α k _ _ _ _ _ _ _ _
        frozen.distinct hdΓ hc ⟨hU.1,hU.2.1,hΓ⟩
      exact ⟨⟨hraw.1.1,hraw.2⟩,hH⟩
  | unusedReset d v hdJ hdH D ih =>
      obtain ⟨hJ,hH⟩ := ih α hi hs
      exact ⟨(unused_singleton_reset σ P α k d v _ hdJ).2 hJ,hH⟩

/-- A lawful resolution witness can still be unsafe to normalize: the raw
reset makes the guard true, while normalization moves that guard outside it.
Thus Resolve alone cannot establish semantic normalization correspondence. -/
theorem unsafe_resolve_normalization [DecidableEq Clock] (c : Clock)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (k : STLTableau.Judgement.Position P) :
    ∃ (J : MixedJ Clock Var) (F : Section3.TransitionForm Clock Var),
      Nonempty (Resolve J J J) ∧ Section3.TransitionForm.normalize? J = some F ∧
      Judgement.holds σ P (fun _ => 1) k J ∧ ¬ F.holds σ P (fun _ => 1) k := by
  let R := ClockResetSet.singleton c 0
  let J : MixedJ Clock Var := .reset R (.clock c .eq 0)
  let F : Section3.TransitionForm Clock Var := (Section3.TransitionForm.ofState (Section3.StateForm.ofGuard (⟨c,.eq,0⟩ : Guard Clock))).underReset R
  refine ⟨J,F,⟨.reset R (.leaf (.clock c .eq 0))⟩,rfl,?_,?_⟩
  · simp [J,R,Judgement.holds,ClockRelation.Holds]
  · simp [F,Section3.TransitionForm.underReset,Section3.TransitionForm.ofState,
      Section3.TransitionForm.holds,Section3.StateForm.ofGuard,Section3.StateForm.holds,
      Guard.holds,ClockRelation.Holds]

end STLTableau.Section4.Finiteness
