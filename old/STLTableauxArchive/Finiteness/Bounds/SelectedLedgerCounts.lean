/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import Batteries.Tactic.OpenPrivate
import STLTableaux.Finiteness.Bounds.SelectedRetainedCount
import STLTableaux.Finiteness.Derivation.Selection.SelectedLedgerPrivacy

section
set_option linter.unusedSimpArgs false
namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock]

/-- Every branch source has exactly one of the three predicate constructors. -/
theorem rawLedger_length_decomposition
    (L : List (RawLedgerEntry (Clock := Clock) (Var := Var))) :
    L.length = (L.filterMap RawLedgerEntry.plainFormula).length +
      (L.filterMap RawLedgerEntry.upperFormula).length +
      (L.filterMap RawLedgerEntry.boundedSource).length := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [RawLedgerEntry.plainFormula, RawLedgerEntry.upperFormula, RawLedgerEntry.boundedSource] at ih
    cases hs : e.source <;>
      simp only [List.length_cons, List.filterMap_cons, RawLedgerEntry.plainFormula,
        RawLedgerEntry.upperFormula, RawLedgerEntry.boundedSource, hs,
        List.length_cons] <;> omega

/-- The recorded sources in the `↑↓` form are counted by the local
predicates of that form in the input. -/
theorem SelectedTree.bounded_ledger_length_bound
    {E : Set (Predicate Clock Var)} {U : Set Clock}
    {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    {N : Section3.StateForm Clock Var} {owned : OwnedPending J R W} {H Er : MixedJ Clock Var}
    (T : SelectedTree E U owned H Er)
    (hLocal : ∀l,l∈owned.locals ↔l∈N.locals) :
    (T.rawLedger.filterMap RawLedgerEntry.boundedSource).length≤Fintype.card (BoundedLocal N) := by
  classical
  let L := T.rawLedger.filterMap RawLedgerEntry.boundedSource
  have hm : ∀p∈L,Local.predicate p∈N.locals ∧IsBoundedPredicate p := by
    intro p hp
    obtain ⟨e,he,hp⟩ := List.mem_filterMap.mp hp
    have hs : e.source=p ∧IsBoundedPredicate p := by
      cases hs : e.source with
      | plain | upper => simp [RawLedgerEntry.boundedSource,hs] at hp
      | bounded c d m r kind I φ =>
        have hEq : Predicate.bounded c d m r kind I φ=p := by
          simpa [RawLedgerEntry.boundedSource,hs] using hp
        exact ⟨hEq,hEq ▸ trivial⟩
    exact ⟨(hLocal _).1 (hs.1 ▸ T.bounded_ledger_origin he (hs.1 ▸ hs.2)),hs.2⟩
  let f : {p : Predicate Clock Var // p∈L.toFinset} →BoundedLocal N := fun p=>⟨p.val,hm p.val (List.mem_toFinset.mp p.property)⟩
  have hi : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    exact congrArg (fun z : BoundedLocal N=>z.val) h
  have hc := Fintype.card_le_of_injective f hi
  simpa [L,List.toFinset_card_of_nodup T.bounded_ledger_nodup] using hc

def RawLedgerEntry.upperSource (e : RawLedgerEntry (Clock := Clock) (Var := Var)) : Option (Predicate Clock Var) :=
  match e.source with | p@(.upper _ _ _ _ _) => some p | _ => none

end STLTableau.Section4.Finiteness
end

namespace STLTableau.Section4.Finiteness
open Section3
open TruthPartitionIntervals
variable {Clock Var : Type*} [DecidableEq Clock]
namespace InputOrigins
variable {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    {N : Section3.StateForm Clock Var}

/-- An upper credit true now excludes every ended source of this unbounded
formula. This is the exclusivity needed to count full retained labels. -/
theorem unbounded_endedFamily_empty_of_truth (O : InputOrigins σ P α k N)
    (kind : TemporalKind) (a : NNReal) (φ : Formula Var) (hk : k.val<P.size)
    (ht : PieceTrue σ P (timedFormula kind (.unbounded a) φ) ⟨k.val,hk⟩) :
    O.endedFamily kind (.unbounded a) φ=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hFamily,hNotConnected⟩ := Finset.mem_filter.mp hq
  have hBefore := (O.classification q).resolve_left hNotConnected
  obtain ⟨c,d,m,r,heq⟩ := (mem_boundedFamily _ _ _ _ _).1 hFamily
  have hqf : q.val.formula = timedFormula kind (.unbounded a) φ := by
    rw [heq]
    cases kind <;> rfl
  let b : TruthBlock σ P (timedFormula kind (.unbounded a) φ) :=
    ⟨O.last q,by rw [←hqf]; exact O.is_end q⟩
  let c := truthBlockOf σ P (timedFormula kind (.unbounded a) φ) ⟨k.val,hk⟩ ht
  have he := unbounded_truthBlock_unique σ P kind a φ b c
  have heLast : O.last q=c.val := congrArg Subtype.val he
  have hGe : k.val≤c.val.val := connected_le_end c ⟨k.val,hk⟩ (blockOf_connected _ _ ht)
  have hv := congrArg Fin.val heLast
  omega

end InputOrigins
end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock]

open private leftClock_support from STLTableaux.Finiteness.Derivation.Selection.SelectedLedgerPrivacy in
private theorem leftClock_nodup
    (L : List (RawLedgerEntry (Clock := Clock) (Var := Var)))
    (hp : L.Pairwise (fun e f=>Disjoint (syntaxClocks (.predicate e.source)) (syntaxClocks (.predicate f.source)))) :
    (L.filterMap RawLedgerEntry.leftClock).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons e L ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hp
    simp only [List.filterMap_cons]
    cases hc : e.leftClock with
    | none => exact ih ht
    | some c =>
      apply List.nodup_cons.mpr
      refine ⟨?_,ih ht⟩
      intro hm
      obtain ⟨f,hf,hfc⟩ := List.mem_filterMap.mp hm
      exact Set.disjoint_left.mp (hh f hf) (leftClock_support e c hc) (leftClock_support f c hfc)

/-- Actual clocked event occurrences have distinct left clocks. -/
theorem SelectedTree.rawLedger_leftClocks_nodup
    {E : Set (Predicate Clock Var)} {U : Set Clock}
    {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    {owned : OwnedPending J R W} {H Er : MixedJ Clock Var}
    (T : SelectedTree E U owned H Er) :
    (T.rawLedger.filterMap RawLedgerEntry.leftClock).Nodup :=
  leftClock_nodup _ T.rawLedger_sources_pairwise_disjoint

end STLTableau.Section4.Finiteness
