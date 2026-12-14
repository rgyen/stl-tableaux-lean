/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.ClockAllocation.SelectedSuccessorRoles
import STLTableaux.Finiteness.Derivation.Selection.SelectedSuccessorOrigins

/-! Before a true piece with no upper event on the preceding step, the
actual successor role map has a vacant regular slot, even counting guards. -/
namespace STLTableau.Section4.Finiteness
open Section3 TruthPartitionIntervals Alternation InputOrigins
open scoped STL
variable {Clock Var : Type*} [DecidableEq Clock]
variable {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    {N : Section3.StateForm Clock Var}
open SideBounds
variable {Slot : Type*} [Fintype Slot]
    {J H Er : MixedJ Clock Var} {W : Set Clock} {owned : OwnedPending J N.resets W}
    {F : Section3.TransitionForm Clock Var} {M : Section3.StateForm Clock Var}
    {τ : Slot → FiniteInventory.Triple Clock Var} {incoming : Equiv.Perm Clock}

theorem before_open (O : InputOrigins σ P α k N)
    (T : SelectedTree O.eligible O.strictClocks owned H Er)
    (root : Formula Var) (hBelow : ∀e ∈ T.rawLedger,e.source.formula ≼ root)
    (hInput : SafeNormalization J (.ofState N)) (hLocal : ∀l,l ∈ owned.locals ↔ l ∈ N.locals)
    (frame : SlotFrame τ N incoming) (newSlot : ↥(rootTemporalSignatures root) → Slot)
    (hFamily : ∀sig,SlotFrame.slotFamily τ (newSlot sig)=sig.val)
    (hEmpty : owned.nextInputs=[])
    (hSafe : SafeNormalization H F) (hn : F.nextPart=some M)
    (kind : TemporalKind) (I : BoundedTimeInterval) (φ : Formula Var)
    (hk : k.val < P.size) (L : Fin P.size) (hadj : L.val = k.val + 1)
    (hr : 2 ≤ intervalResolution (.bounded I))
    (htL : PieceTrue σ P (boundedTemporal kind I φ) L)
    (noneUpper : ∀ e ∈ T.rawLedger, ∀ c m, e.source ≠ .upper c m kind (.bounded I) φ) :
    (SlotFrame.occupiedFamily τ (selectedNextRole root T frame newSlot M)
      kind (.bounded I) φ).card < intervalResolution (.bounded I) := by
  classical
  have cover := T.selectedNextRole_owner_cover O root hBelow hInput hLocal frame newSlot
    hFamily hEmpty hSafe hn kind (.bounded I) φ
  have bound := T.successor_occupiedFamily_card_le τ (selectedNextRole root T frame newSlot M)
    (retrospectiveRoleMap root T frame newSlot) hSafe kind (.bounded I) φ cover
  have hz : family F.current kind (.bounded I) φ false = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨hl,hu⟩ := Finset.mem_filter.mp hl
    simp only [Bool.false_eq_true, if_false] at hu
    obtain ⟨c,m,rfl⟩ := hu
    obtain ⟨e,he,hs⟩ := (T.normalized_retained_nonatomic_iff hSafe
      (.upper c m kind (.bounded I) φ) (by simp [Predicate.IsAtomic])).mp
        ((Set.Finite.mem_toFinset _).mp hl)
    exact noneUpper e he c m hs
  rw [hz,Finset.card_empty,zero_add] at bound
  have hm : (family F.current kind (.bounded I) φ true).card ≤
      (O.endedFamily kind (.bounded I) φ).card := by
    apply Finset.card_le_card_of_surjOn (fun q => Local.predicate q.val)
    intro l hl
    obtain ⟨hl,hb⟩ := Finset.mem_filter.mp hl
    simp only [if_true] at hb
    obtain ⟨c,d,m,r,rfl⟩ := hb
    obtain ⟨e,he,hs⟩ := (T.normalized_retained_nonatomic_iff hSafe
      (.bounded c d m r kind (.bounded I) φ) (by simp [Predicate.IsAtomic])).mp
        ((Set.Finite.mem_toFinset _).mp hl)
    have hbounded : IsBoundedPredicate e.source := by rw [hs]; trivial
    let q : BoundedLocal N := ⟨e.source,
      (hLocal _).1 (T.bounded_ledger_origin he hbounded), hbounded⟩
    have hmem : q ∈ boundedFamily N kind (.bounded I) φ :=
      (mem_boundedFamily _ _ _ _ _).mpr ⟨_,_,_,_,hs⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨hmem, fun hconn =>
      T.ledger_source_not_eligible he ⟨q,rfl,hconn⟩⟩, congrArg Local.predicate hs⟩
  apply lt_of_le_of_lt (bound.trans hm)
  by_cases ht : PieceTrue σ P (boundedTemporal kind I φ) ⟨k.val,hk⟩
  · exact O.endedFamily_card_add_one_le_resolution kind (.bounded I) φ hk (by cases kind <;> exact ht)
  · exact lt_of_le_of_lt (Finset.card_filter_le _ _) (false_to_true O kind I φ hk L hadj hr ht htL)

end STLTableau.Section4.Finiteness
