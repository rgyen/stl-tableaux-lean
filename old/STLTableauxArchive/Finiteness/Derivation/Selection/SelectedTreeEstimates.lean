/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Finiteness.Bounds.SelectedRetainedCount
import STLTableaux.Finiteness.Derivation.Selection.SelectedClockSupport
import STLTableaux.Finiteness.Derivation.Selection.SelectedConstantProvenance
import STLTableauxArchive.Finiteness.Bounds.SelectedLedgerCounts
import STLTableauxArchive.Finiteness.Derivation.Selection.NormalizedBranchConstants
import STLTableauxArchive.Finiteness.Derivation.Selection.SelectedFreshClockSupport
import STLTableauxArchive.Finiteness.Inventory.NormalizedFormConstants
import Batteries.Tactic.OpenPrivate

/-! Clock support, recorded branch counts and bounds on the locals of a selected tree. -/

namespace STLTableau.Section4.Finiteness
open Section3
open STLTableau.ExpansionRule
open Finiteness
open scoped STL
variable {Clock Var : Type*}

theorem RawBranch.normalized_constants [DecidableEq Clock]
    {p : Predicate Clock Var} {B : MixedJ Clock Var} (h : RawBranch p B)
    {F : Section3.TransitionForm Clock Var} (hSafe : SafeNormalization B F) :
    FormConstantsWithin (branchConstants p) F := by
  cases h with
  | finite hr hm => exact finite_raw_constants hr hm hSafe.normalizes
  | infinite hr hm => exact infinite_raw_constants hr hm hSafe.normalizes
  | opening c m kind a φ => exact opening_zero_constants c m kind a φ hSafe.normalizes

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock]

/-- The identical reset conclusion for the same tree's erased output. -/
theorem SelectedTree.erased_reset_agreement
    {E : Set (Predicate Clock Var)} {U : Set Clock}
    {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    {owned : OwnedPending J R W} {H Er : MixedJ Clock Var}
    (T : SelectedTree E U owned H Er)
    {F : Section3.TransitionForm Clock Var} (hF : SafeNormalization Er F) :
    ∀ c ∈ W, F.current.resets.value c = R.value c := by
  rw [safe_reset_map hF]
  exact T.raw_reset_agreement.2

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}
variable [DecidableEq Clock]

theorem SelectedTree.freshClocks_length
    {E : Set (Predicate Clock Var)} {U : Set Clock}
    {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    {owned : OwnedPending J R W} {H Er : MixedJ Clock Var}
    (T : SelectedTree E U owned H Er) : T.freshClocks.length=T.rawLedger.length := by
  induction T with
  | zero => rfl
  | ordinary owned choice tail ih => exact congrArg Nat.succ ih
  | required owned choice tail ih => exact ih
  | optional owned choice upper forced tail ih => exact congrArg Nat.succ ih

/-- Actual normalized whole-form support follows from the same raw output. -/
theorem SelectedTree.normalized_clock_support
    {E : Set (Predicate Clock Var)} {U : Set Clock}
    {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    {owned : OwnedPending J R W} {H Er : MixedJ Clock Var}
    (T : SelectedTree E U owned H Er) {F : Section3.TransitionForm Clock Var}
    (hSafe : SafeNormalization H F) :
    F.allClocks⊆inputClockSupport J R∪{c | c∈T.freshClocks} :=
  hSafe.allClocks_subset_syntax.trans T.syntax_clock_support.1

end STLTableau.Section4.Finiteness

section
set_option linter.unusedSimpArgs false
namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock]

private theorem list_length_le_finset {α : Type*} (L : List α) (Q : Finset α)
    (hn : L.Nodup) (hm : ∀ a∈L,a∈Q) : L.length≤Q.card := by
  classical
  rw [← List.toFinset_card_of_nodup hn]
  exact Finset.card_le_card (fun a ha=>hm a (List.mem_toFinset.mp ha))

/-- Actual raw branch count: incoming `↑↓` sources and two formula inventories. -/
theorem SelectedTree.rawLedger_length_bound
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    {N : Section3.StateForm Clock Var} (O : InputOrigins σ P α k N)
    {J : MixedJ Clock Var} {W : Set Clock} {owned : OwnedPending J N.resets W}
    {H Er : MixedJ Clock Var} (T : SelectedTree O.eligible O.strictClocks owned H Er)
    (hLocal : ∀l,l∈owned.locals ↔l∈N.locals)
    (Q : Finset (Formula Var)) (hQ : ∀e∈T.rawLedger,e.source.formula∈Q) :
    T.rawLedger.length≤Fintype.card (BoundedLocal N)+2*Q.card := by
  classical
  have hp := list_length_le_finset (T.rawLedger.filterMap RawLedgerEntry.plainFormula) Q
    (T.plainConsumed_nodup.sublist T.plain_ledger_sublist) (by
      intro φ hφ
      obtain ⟨e,he,hφ⟩ := List.mem_filterMap.mp hφ
      have hf : e.source.formula=φ := by
        cases hs : e.source with
        | plain ψ => simpa [RawLedgerEntry.plainFormula,hs,Predicate.formula] using hφ
        | upper | bounded => simp [RawLedgerEntry.plainFormula,hs] at hφ
      exact hf ▸ hQ e he)
  have hu := list_length_le_finset (T.rawLedger.filterMap RawLedgerEntry.upperFormula) Q
    (T.upper_ledger_formulas_nodup (fun p hp q hq he=>O.eligible_unique_formula hp hq he)
      (fun c m kind I φ hm=>O.no_upper c m kind I φ ((hLocal _).1 hm))) (by
      intro φ hφ
      obtain ⟨e,he,hφ⟩ := List.mem_filterMap.mp hφ
      have hf : e.source.formula=φ := by
        cases hs : e.source with
        | upper c m kind I ψ =>
          have heq : timedFormula kind I ψ=φ := by simpa [RawLedgerEntry.upperFormula,hs] using hφ
          cases kind <;> simpa [hs,Predicate.formula,timedFormula] using heq
        | plain | bounded => simp only [RawLedgerEntry.upperFormula,hs] at hφ; cases hφ
      exact hf ▸ hQ e he)
  have hb := T.bounded_ledger_length_bound hLocal
  have hd := rawLedger_length_decomposition T.rawLedger
  omega

private theorem upper_projection_lengths
    (L : List (RawLedgerEntry (Clock := Clock) (Var := Var))) :
    (L.filterMap RawLedgerEntry.upperSource).length=(L.filterMap RawLedgerEntry.upperFormula).length := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [RawLedgerEntry.upperSource,RawLedgerEntry.upperFormula] at ih
    cases hs : e.source <;> simpa [List.filterMap_cons,RawLedgerEntry.upperSource,RawLedgerEntry.upperFormula,hs] using ih

/-- Full labels include atomic unclocked sources as well as retained expansions. -/
theorem SelectedTree.current_locals_card_bound
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    {N : Section3.StateForm Clock Var} (O : InputOrigins σ P α k N)
    {J : MixedJ Clock Var} {W : Set Clock} {owned : OwnedPending J N.resets W}
    {H Er : MixedJ Clock Var} {F : Section3.TransitionForm Clock Var}
    (T : SelectedTree O.eligible O.strictClocks owned H Er)
    (hLocal : ∀l,l∈owned.locals ↔l∈N.locals) (hSafe : SafeNormalization H F)
    (Q : Finset (Formula Var))
    (hQ : ∀p,Local.predicate p∈F.current.locals→p.formula∈Q) :
    F.current.locals_finite.toFinset.card≤Fintype.card (BoundedLocal N)+2*Q.card+3 := by
  classical
  let plains : Finset (Local Clock Var) := Q.image (fun φ=>.predicate (.plain φ))
  let uppers := (T.rawLedger.filterMap RawLedgerEntry.upperSource).toFinset.image Local.predicate
  let bounds : Finset (Local Clock Var) := Finset.univ.image (fun q : BoundedLocal N=>Local.predicate q.val)
  let others : Finset (Local Clock Var) := {.terminal,.marker .open,.marker .closed}
  have hcover : F.current.locals_finite.toFinset⊆plains∪uppers∪bounds∪others := by
    intro l hl
    have hl : l∈F.current.locals := by simpa using hl
    cases l with
    | terminal => simp [others]
    | marker m => cases m <;> simp [others]
    | predicate p =>
      cases p with
      | plain φ =>
        have hm := hQ (.plain φ) hl
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨φ,hm,rfl⟩)))
      | upper c m kind I φ =>
        obtain ⟨e,he,hs⟩ := (T.normalized_retained_nonatomic_iff hSafe _ (by simp [Predicate.IsAtomic])).1 hl
        have hm : Predicate.upper c m kind I φ∈T.rawLedger.filterMap RawLedgerEntry.upperSource :=
          List.mem_filterMap.mpr ⟨e,he,by simp [RawLedgerEntry.upperSource,hs]⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr hm,rfl⟩)))
      | bounded c d m r kind I φ =>
        obtain ⟨e,he,hs⟩ := (T.normalized_retained_nonatomic_iff hSafe _ (by simp [Predicate.IsAtomic])).1 hl
        have hb : IsBoundedPredicate e.source := by simp [hs,IsBoundedPredicate]
        have hm := (hLocal _).1 (T.bounded_ledger_origin he hb)
        let q : BoundedLocal N := ⟨.bounded c d m r kind I φ,hs ▸ hm,trivial⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩))
  have hp : plains.card≤Q.card := Finset.card_image_le
  have hb : bounds.card≤Fintype.card (BoundedLocal N) := by
    exact (Finset.card_image_le).trans_eq (Finset.card_univ)
  have hu : uppers.card≤Q.card := by
    have hnodup := T.upper_ledger_formulas_nodup
      (fun p hp q hq he=>O.eligible_unique_formula hp hq he)
      (fun c m kind I φ hm=>O.no_upper c m kind I φ ((hLocal _).1 hm))
    apply (Finset.card_image_le.trans (List.toFinset_card_le _)).trans
    rw [upper_projection_lengths]
    apply list_length_le_finset _ Q hnodup
    intro φ hφ
    obtain ⟨e,he,hφ⟩ := List.mem_filterMap.mp hφ
    cases hs : e.source with
    | plain | bounded => simp only [RawLedgerEntry.upperFormula,hs] at hφ; cases hφ
    | upper c m kind I ψ =>
      have hl : Local.predicate (.upper c m kind I ψ)∈F.current.locals :=
        (T.normalized_retained_nonatomic_iff hSafe _ (by simp [Predicate.IsAtomic])).2 ⟨e,he,hs⟩
      have heq : timedFormula kind I ψ=φ := by simpa [RawLedgerEntry.upperFormula,hs] using hφ
      have hh := hQ _ hl
      cases kind <;> simpa [Predicate.formula,timedFormula] using heq ▸ hh
  have ho : others.card≤3 := by simp [others]
  have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hc1 := Finset.card_union_le (plains∪uppers) bounds
  have hc2 := Finset.card_union_le plains uppers
  omega

end STLTableau.Section4.Finiteness
end

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}
variable [DecidableEq Clock]

open private normalizedNextPredicates next_predicates_safe owned_next entry_next_iff from STLTableaux.Finiteness.Derivation.Selection.SelectedLedger in
/-- The same exact next-predicate provenance for the erased output of this tree. -/
theorem SelectedTree.erased_next_provenance
    {E : Set (Predicate Clock Var)} {U : Set Clock}
    {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    {owned : OwnedPending J R W} {H Er : MixedJ Clock Var}
    (T : SelectedTree E U owned H Er)
    {F : Section3.TransitionForm Clock Var} (hF : SafeNormalization Er F)
    {N : Section3.StateForm Clock Var} (hn : F.nextPart = some N) (p : Predicate Clock Var) :
    Local.predicate p ∈ N.locals ↔
      (∃ K ∈ owned.nextInputs, p ∈ K.currentPredicates) ∨
      ∃ entry ∈ T.rawLedger, ∃ K, Conjunct entry.body (.next K) ∧ p ∈ K.currentPredicates := by
  have he : Local.predicate p ∈ N.locals ↔ p ∈ nextCurrentPredicates Er := by
    rw [← next_predicates_safe hF]
    simp only [normalizedNextPredicates,hn,Set.mem_setOf_eq]
  rw [he,T.raw_next_provenance p |>.2,owned_next owned p]
  exact or_congr Iff.rfl (by
    constructor
    · rintro ⟨entry,hm,hp⟩
      exact ⟨entry,hm,(entry_next_iff entry p).1 hp⟩
    · rintro ⟨entry,hm,hp⟩
      exact ⟨entry,hm,(entry_next_iff entry p).2 hp⟩)

end STLTableau.Section4.Finiteness
