/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Finiteness.Derivation.CurrentGuardProjection
import STLTableaux.Finiteness.Derivation.DerivationNumeric
import STLTableaux.Finiteness.Derivation.InheritedResetExposure
import STLTableaux.Finiteness.Derivation.ResolveFreeSupport
import STLTableaux.Finiteness.Derivation.RetainedSourceNormalization
import STLTableauxArchive.Finiteness.Derivation.ResolutionNumericSupport

/-! Derived resolution steps, their normalized presentations and their semantic consequences. -/

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

/-- Gather an independently scoped pending requirement under a reset whose
bound values it does not use. This is the cross-parent plain-demand bridge. -/
theorem ACIdem.gather_reset_right (R : ClockResetSet Clock) (J K : MixedJ Clock Var)
    (h : Disjoint R.clocks K.freeClocks) :
    ACIdem (.conj (.reset R J) K) (.reset R (.conj J K)) :=
  .trans (.conj (.refl _) (.symm (.resetUnused R K h))) (.symm (.resetDistrib R J K))

/-- Splitting compatible paired resets retains the requested outer order. -/
theorem ACIdem.split_consistent_resets (R S : ClockResetSet Clock) (J : MixedJ Clock Var)
    (h : R.Consistent S) : ACIdem (.reset (R.union S) J) (.reset R (.reset S J)) := by
  rw [reset_union_comm_of_consistent R S h]
  exact .symm (.resetNested R S J)

/-- Concrete frozen-successor certificates exist for each literal defer family.
The certificate contains actual rule membership and exact syntax occurrences. -/
def FrozenByUpper.defer [DecidableEq Clock] (c d : Clock) (m ℓ : Marker)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) (hcd : c ≠ d) :
    FrozenByUpper c d m ℓ kind I φ := by
  cases I with
  | bounded I =>
      cases kind with
      | always =>
          refine ⟨hcd,m,Judgement.ofFinite (ExpansionRule.upperAlways_defer c d m ℓ I φ),
            _,.finite (.upperAlways c d m I φ hcd) ?_,.here _,.defer (.right (.here _))⟩
          cases ℓ <;> simp [ExpansionRule.upperAlways]
      | eventually =>
          refine ⟨hcd,m,Judgement.ofFinite (ExpansionRule.upperEventually_defer c d m ℓ I φ),
            _,.finite (.upperEventually c d m I φ hcd) ?_,.here _,.defer (.right (.here _))⟩
          cases ℓ <;> simp [ExpansionRule.upperEventually]
  | unbounded a =>
      cases kind with
      | always =>
          refine ⟨hcd,m,Judgement.ofUnbounded (UnboundedClocked.upperAlwaysDefer c d m ℓ a φ),
            _,.infinite (.upperAlways c d m a φ hcd) ?_,.here _,.defer (.right (.here _))⟩
          cases ℓ <;> simp [UnboundedClocked.upperAlwaysBranches]
      | eventually =>
          refine ⟨hcd,m,Judgement.ofUnbounded (UnboundedClocked.upperEventuallyDefer c d m ℓ a φ),
            _,.infinite (.upperEventually c d m a φ hcd) ?_,.here _,.defer (.here _)⟩
          cases ℓ <;> simp [UnboundedClocked.upperEventuallyBranches]

/-- Every enabled literal check branch supplies the paired frozen shape.
Eventuality's zero-lower branch is plain rather than a check and is excluded
by the syntactic branch-list side condition, not a semantic premise. -/
def FrozenByUpper.check [DecidableEq Clock] (c d : Clock) (b ℓ : Marker)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) (hcd : c ≠ d)
    (henabled : kind = .always ∨ lowerEndpoint I ≠ 0) :
    FrozenByUpper c d ℓ ℓ kind I φ := by
  cases I with
  | bounded I =>
      cases kind with
      | always =>
          refine ⟨hcd,b,Judgement.ofFinite (ExpansionRule.upperAlways_check c d b ℓ I φ),
            _,.finite (.upperAlways c d b I φ hcd) ?_,.right (.here _),
            .check (.right (.here _))⟩
          cases ℓ <;> simp [ExpansionRule.upperAlways]
      | eventually =>
          have ha : I.lower ≠ 0 := by
            intro hzero
            have haNN : lowerEndpoint (.bounded I) ≠ 0 := henabled.resolve_left (by decide)
            exact haNN (Subtype.ext hzero)
          refine ⟨hcd,b,Judgement.ofFinite (ExpansionRule.upperEventually_check c d b ℓ I φ),
            _,.finite (.upperEventually c d b I φ hcd) ?_,.right (.here _),
            .check (.right (.here _))⟩
          cases ℓ <;> simp [ExpansionRule.upperEventually,ha]
  | unbounded a =>
      cases kind with
      | always =>
          refine ⟨hcd,b,Judgement.ofUnbounded (UnboundedClocked.upperAlwaysCheck c d b ℓ a φ),
            _,.infinite (.upperAlways c d b a φ hcd) ?_,.right (.here _),
            .check (.right (.here _))⟩
          cases ℓ <;> simp [UnboundedClocked.upperAlwaysBranches]
      | eventually =>
          have ha : a ≠ 0 := henabled.resolve_left (by decide)
          refine ⟨hcd,b,Judgement.ofUnbounded (UnboundedClocked.upperEventuallyCheck c d b ℓ a φ),
            _,.infinite (.upperEventually c d b a φ hcd) ?_,.right (.here _),
            .check (.right (.here _))⟩
          cases ℓ <;> simp [UnboundedClocked.upperEventuallyBranches,ha]

/-- A concrete singleton non-atomic root is resolvable without a fake empty
context: select the actual conjunction branch and stop at its atomic operands. -/
def Resolve.atomic_plainAnd [DecidableEq Clock] (φ ψ : Formula Var)
    (hφ : (Predicate.plain φ : Predicate Clock Var).IsAtomic)
    (hψ : (Predicate.plain ψ : Predicate Clock Var).IsAtomic) :
    Resolve (Clock := Clock) (.predicate (.plain (.and φ ψ)))
      (.conj (.predicate (.plain (.and φ ψ)))
        (.conj (.predicate (.plain φ)) (.predicate (.plain ψ))))
      (.conj (.predicate (.plain φ)) (.predicate (.plain ψ))) := by
  refine .expandSolo (.finite (.plainAnd φ ψ)
    (B := .conj (.predicate (.plain φ)) (.predicate (.plain ψ))) ?_) ?_ ?_
    (.conj (.leaf (.atomic _ hφ)) (.leaf (.atomic _ hψ)))
  · simp [ExpansionRule.plainAnd]
  · simp [Predicate.IsAtomic]
  · simp [FreshWithoutContext,resetNames,Judgement.ofFinite]

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness.InheritedResetExposure
open Section3
variable {Clock Var : Type*}
variable [DecidableEq Clock]

/-- Expose the already inherited assignment only around the focused conjunct;
the other pending context remains literal and under the same inherited reset. -/
theorem expose_conjunct (R : ClockResetSet Clock) (d : Clock) (v : NNReal)
    (hv : R.value d = some v) (J Γ : MixedJ Clock Var) :
    StructuralEq (.reset R (.conj J Γ))
      (.reset R (.conj (.reset (ClockResetSet.singleton d v) J) Γ)) :=
  .trans (.resetDistrib R J Γ)
    (.trans (.conj (expose R d v hv J) (.refl _))
      (.symm (.resetDistrib R (.reset (ClockResetSet.singleton d v) J) Γ)))

/-- Duplicating the inner binder changes neither the established erased/full
normalization correspondence nor the retained outer reset on both outputs. -/
theorem optional_erased_normalizes
    (R : ClockResetSet Clock) (c d : Clock) (m ℓ : Marker)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) (Γ H A : MixedJ Clock Var)
    (hr : R.value d = some 0) (frozen : FrozenByUpper c d m ℓ kind I φ)
    (hdΓ : d ∉ Γ.freeClocks)
    (D : Resolve (.conj (.predicate (.upper c m kind I φ))
      (.conj (.marker ℓ) (withBoundaryGuard c (Marker.imp ℓ m) Γ))) H A)
    {F : Section3.TransitionForm Clock Var}
    (hF : Section3.TransitionForm.normalize? (.reset R H) = some F) :
    Section3.TransitionForm.normalize? (.reset R A) = some F.atomicProjection :=
  (optional_boundary_with_inherited_reset R c d m ℓ kind I φ Γ H A hr frozen hdΓ D).normalize_erased_of_full hF

end STLTableau.Section4.Finiteness.InheritedResetExposure

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

/-- The local soundness conclusion uses only the INPUT numeric invariant.
All internal numeric obligations are derived by forward propagation from the
input and non-predicate leaves; no all-node assumption remains. -/
theorem Resolve.recover_from_input_numeric [DecidableEq Clock]
    {J H A : MixedJ Clock Var} (D : Resolve J H A) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (hi : Judgement.EvaluatedNumeric σ P α k J)
    (hs : Judgement.holds σ P α k A) :
    Judgement.holds σ P α k J ∧ Judgement.holds σ P α k H := by
  have hocc := (D.numeric_occurrences_and_outputs σ P α k hi
    (holds_implies_nonPredicate σ P α k hs)).1
  exact D.recover_of_numericOccurrences σ P α k hocc hs

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}
namespace SafeNormalization

theorem paired_reset [DecidableEq Clock]
    {J : MixedJ Clock Var} {F : Section3.TransitionForm Clock Var} (h : SafeNormalization J F)
    (c d : Clock) (a : NNReal)
    (hc : Disjoint (ClockResetSet.singleton c a).clocks F.current.guardClocks)
    (hd : Disjoint (ClockResetSet.singleton d 0).clocks F.current.guardClocks) :
    SafeNormalization (.reset ((ClockResetSet.singleton c a).union (ClockResetSet.singleton d 0)) J)
      (F.underReset ((ClockResetSet.singleton c a).union (ClockResetSet.singleton d 0))) := by
  apply SafeNormalization.reset _ h
  rw [ClockResetSet.clocks_union]
  exact hc.union_left hd

/-- A nested singleton check-reset certificate can target exactly the same
normal form as the literal paired-reset branch. All three semantic laws above
then apply to both presentations, with no assumed semantic equivalence. -/
theorem nested_pair_reset [DecidableEq Clock]
    {J : MixedJ Clock Var} {F : Section3.TransitionForm Clock Var} (h : SafeNormalization J F)
    (c d : Clock) (a : NNReal) (hcd : c ≠ d)
    (hc : Disjoint (ClockResetSet.singleton c a).clocks F.current.guardClocks)
    (hd : Disjoint (ClockResetSet.singleton d 0).clocks F.current.guardClocks) :
    SafeNormalization (.reset (ClockResetSet.singleton c a)
      (.reset (ClockResetSet.singleton d 0) J))
      (F.underReset ((ClockResetSet.singleton c a).union (ClockResetSet.singleton d 0))) := by
  have hn := SafeNormalization.reset (ClockResetSet.singleton c a)
    (SafeNormalization.reset (ClockResetSet.singleton d 0) h hd) hc
  rw [underReset_pair F c d a hcd] at hn
  exact hn

end SafeNormalization
end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

 theorem retainedSource_invariant (p : Predicate Clock Var)
    (F : Section3.TransitionForm Clock Var) (hd : Disjoint F.current.resets.clocks
      (Section3.Judgement.freeClocks (.predicate p)))
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (hp : ∀ hk : k.val < P.size, p.Invariant σ P α k hk)
    (hF : F.EvaluatedInvariant σ P α k) :
    (retainedSource p F).EvaluatedInvariant σ P α k := by
  apply (retainedSource_compatible p F hd).evaluatedInvariant σ P α k _ hF
  refine ⟨?_,?_⟩
  · intro l hl
    have he : l = .predicate p := hl
    subst l
    simpa only [Section3.TransitionForm.ofState,Section3.StateForm.ofLocal,Local.EvaluatedInvariant,Local.toJudgement,
      Section3.Judgement.EvaluatedInvariant,ClockResetSet.apply_empty] using hp
  · intro N hn
    cases hn

 theorem retainedSource_holds (p : Predicate Clock Var)
    (F : Section3.TransitionForm Clock Var) (hd : Disjoint F.current.resets.clocks
      (Section3.Judgement.freeClocks (.predicate p)))
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (hp : Section3.Judgement.holds σ P α k (.predicate p)) (hF : F.holds σ P α k) :
    (retainedSource p F).holds σ P α k := by
  apply ((retainedSource_compatible p F hd).holds σ P α k).2
  refine ⟨⟨⟨?_,?_⟩,trivial⟩,hF⟩
  · intro g hg
    exact False.elim hg
  · intro l hl
    have he : l = .predicate p := hl
    subst l
    simpa only [Section3.TransitionForm.ofState,Section3.StateForm.ofLocal,ClockResetSet.apply_empty,Local.holds,Local.toJudgement] using hp

/-- Backward assembly from the strict smaller pending context's actual tail
resolution and safety certificates. No whole-resolver existence premise. -/
theorem assemble_expandCtx [DecidableEq Clock] {p : Predicate Clock Var}
    {B Γ H A : MixedJ Clock Var} {F : Section3.TransitionForm Clock Var}
    (raw : RawBranch p B) (hp : ¬ p.IsAtomic) (fresh : FreshFor p B Γ)
    (tail : Resolve (.conj B Γ) H A)
    (hH : SafeNormalization H F) (hA : SafeNormalization A F.atomicProjection)
    (hd : Disjoint F.current.resets.clocks (Section3.Judgement.freeClocks (.predicate p))) :
    Nonempty (Resolve (.conj (.predicate p) Γ) (.conj (.predicate p) H) A) ∧
      SafeNormalization (.conj (.predicate p) H) (retainedSource p F) ∧
      SafeNormalization A (retainedSource p F).atomicProjection := by
  refine ⟨⟨.expandCtx raw hp fresh tail⟩,hH.retain_source p hd,?_⟩
  rw [retainedSource_projection p hp]
  exact hA

 theorem assemble_expandSolo [DecidableEq Clock] {p : Predicate Clock Var}
    {B H A : MixedJ Clock Var} {F : Section3.TransitionForm Clock Var}
    (raw : RawBranch p B) (hp : ¬ p.IsAtomic) (fresh : FreshWithoutContext p B)
    (tail : Resolve B H A)
    (hH : SafeNormalization H F) (hA : SafeNormalization A F.atomicProjection)
    (hd : Disjoint F.current.resets.clocks (Section3.Judgement.freeClocks (.predicate p))) :
    Nonempty (Resolve (.predicate p) (.conj (.predicate p) H) A) ∧
      SafeNormalization (.conj (.predicate p) H) (retainedSource p F) ∧
      SafeNormalization A (retainedSource p F).atomicProjection := by
  refine ⟨⟨.expandSolo raw hp fresh tail⟩,hH.retain_source p hd,?_⟩
  rw [retainedSource_projection p hp]
  exact hA

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

 theorem Resolve.erased_freeClocks_subset [DecidableEq Clock] {J H A : MixedJ Clock Var}
    (D : Resolve J H A) : A.freeClocks ⊆ J.freeClocks := D.freeClocks_outputs.2

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

theorem canonical_guards_nil_of_empty
    {R : ClockResetSet Clock} {G : List (Section3.Guard Clock)}
    {L : List (Local Clock Var)} {Ns : List (MixedJ Clock Var)} {C : MixedJ Clock Var}
    (h : canonicalSyntax R G L Ns = some C) (hg : currentGuards C = ∅) : G = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro g hm
  have he := canonical_currentGuards h
  rw [hg] at he
  exact (Set.ext_iff.mp he g).2 hm

end STLTableau.Section4.Finiteness
