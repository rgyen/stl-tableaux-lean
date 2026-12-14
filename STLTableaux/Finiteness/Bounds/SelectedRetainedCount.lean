import STLTableaux.Finiteness.Bounds.SelectedOriginCount
import STLTableaux.Finiteness.Derivation.Selection.SelectedRetainedPredicates

/-! Counts of actual entries and retained labels of the same selected tree. -/
set_option linter.unusedSimpArgs false
namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock]

namespace LedgerList

omit [DecidableEq Clock] in
theorem filterMap_fiber_unique {A B : Type*} (f : A → Option B)
    (L : List A) (hn : (L.filterMap f).Nodup) {a b : A} {v : B}
    (ha : a ∈ L) (hb : b ∈ L) (hfa : f a = some v) (hfb : f b = some v) : a=b := by
  induction L with
  | nil => cases ha
  | cons x L ih =>
    cases hx : f x with
    | none =>
      have hn' : (L.filterMap f).Nodup := by simpa only [List.filterMap_cons,hx] using hn
      have ha' : a ∈ L := by
        rcases List.mem_cons.mp ha with rfl | ha
        · rw [hx] at hfa; cases hfa
        · exact ha
      have hb' : b ∈ L := by
        rcases List.mem_cons.mp hb with rfl | hb
        · rw [hx] at hfb; cases hfb
        · exact hb
      exact ih hn' ha' hb'
    | some y =>
      have hn' : y ∉ L.filterMap f ∧(L.filterMap f).Nodup :=
        List.nodup_cons.mp (by simpa only [List.filterMap_cons,hx] using hn)
      rcases List.mem_cons.mp ha with hax | haTail
      · rcases List.mem_cons.mp hb with hbx | hbTail
        · exact hax.trans hbx.symm
        · have hfx : f x = some v := by rw [←hax];exact hfa
          have hv : y = v := Option.some.inj (hx.symm.trans hfx)
          have hm : y ∈ L.filterMap f := by rw [hv];exact List.mem_filterMap.mpr ⟨b,hbTail,hfb⟩
          exact False.elim (hn'.1 hm)
      · rcases List.mem_cons.mp hb with hbx | hbTail
        · have hfx : f x = some v := by rw [←hbx];exact hfb
          have hv : y = v := Option.some.inj (hx.symm.trans hfx)
          have hm : y ∈ L.filterMap f := by rw [hv];exact List.mem_filterMap.mpr ⟨a,haTail,hfa⟩
          exact False.elim (hn'.1 hm)
        · exact ih hn'.2 haTail hbTail

end LedgerList

def RawLedgerEntry.plainFormula (e : RawLedgerEntry (Clock := Clock) (Var := Var)) : Option (Formula Var) :=
  match e.source with | .plain φ => some φ | _ => none

def RawLedgerEntry.upperFormula (e : RawLedgerEntry (Clock := Clock) (Var := Var)) : Option (Formula Var) :=
  match e.source with | .upper _ _ kind I φ => some (timedFormula kind I φ) | _ => none

/-- Required fusion consumes an unclocked predicate without creating a raw branch. -/
theorem SelectedTree.plain_ledger_sublist
    {E : Set (Predicate Clock Var)} {U : Set Clock}
    {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    {owned : OwnedPending J R W} {H Er : MixedJ Clock Var}
    (T : SelectedTree E U owned H Er) :
    (T.rawLedger.filterMap RawLedgerEntry.plainFormula).Sublist T.plainConsumed := by
  induction T with
  | zero => exact List.Sublist.refl _
  | ordinary owned choice tail ih =>
    simp only [SelectedTree.rawLedger, SelectedTree.plainConsumed, List.filterMap_cons, RawLedgerEntry.plainFormula]
    cases hp : choice.p <;>
      simpa only [SelectedTree.rawLedger, SelectedTree.plainConsumed,
        List.filterMap_cons, RawLedgerEntry.plainFormula, hp] using
          (by first | exact ih.cons_cons _ | exact ih)
  | required owned choice tail ih => exact ih.cons _
  | optional owned choice upper forced tail ih =>
    simpa only [SelectedTree.rawLedger, SelectedTree.plainConsumed,
      List.filterMap_cons, RawLedgerEntry.plainFormula, forced] using ih

noncomputable def upperFamilyEvents (L : List (RawLedgerEntry (Clock := Clock) (Var := Var)))
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) : Finset (RawLedgerEntry (Clock := Clock) (Var := Var)) := by
  classical
  exact L.toFinset.filter (fun e=>∃c m,e.source=.upper c m kind I φ)

noncomputable def boundedFamilyEvents (L : List (RawLedgerEntry (Clock := Clock) (Var := Var)))
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) : Finset (RawLedgerEntry (Clock := Clock) (Var := Var)) := by
  classical
  exact L.toFinset.filter (fun e=>∃c d m r,e.source=.bounded c d m r kind I φ)

variable {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
  {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
  {N : Section3.StateForm Clock Var} (O : InputOrigins σ P α k N)
  {J : MixedJ Clock Var} {W : Set Clock} {owned : OwnedPending J N.resets W}
  {H Er : MixedJ Clock Var}

theorem SelectedTree.upperFamilyEvents_card_le_one
    (T : SelectedTree O.eligible O.strictClocks owned H Er)
    (hLocal : ∀l,l∈owned.locals↔l∈N.locals)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) :
    (upperFamilyEvents T.rawLedger kind I φ).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro e he f hf
  obtain ⟨he,c,m,hs⟩ := Finset.mem_filter.mp he
  obtain ⟨hf,d,r,ht⟩ := Finset.mem_filter.mp hf
  apply LedgerList.filterMap_fiber_unique RawLedgerEntry.upperFormula T.rawLedger
    (T.upper_ledger_formulas_nodup (fun p hp q hq he=>O.eligible_unique_formula hp hq he)
      (fun c m kind I φ hm=>O.no_upper c m kind I φ ((hLocal _).1 hm)))
    (List.mem_toFinset.mp he) (List.mem_toFinset.mp hf) (v:=timedFormula kind I φ)
  · simp [RawLedgerEntry.upperFormula,hs]
  · simp [RawLedgerEntry.upperFormula,ht]

theorem SelectedTree.boundedFamilyEvents_card_le
    (T : SelectedTree O.eligible O.strictClocks owned H Er)
    (hLocal : ∀l,l∈owned.locals↔l∈N.locals)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) :
    (boundedFamilyEvents T.rawLedger kind I φ).card≤(boundedFamily N kind I φ).card := by
  classical
  let A := boundedFamilyEvents T.rawLedger kind I φ
  have hm (e : A) : ∃q : ↥(boundedFamily N kind I φ),q.val.val=e.val.source := by
    obtain ⟨he,c,d,m,r,hs⟩ := Finset.mem_filter.mp e.property
    have hb : IsBoundedPredicate e.val.source := by rw [hs];trivial
    have hp : Local.predicate e.val.source∈N.locals := (hLocal _).1 (T.bounded_ledger_origin (List.mem_toFinset.mp he) hb)
    exact ⟨⟨⟨e.val.source,hp,hb⟩,(mem_boundedFamily _ _ _ _ _).2 ⟨c,d,m,r,hs⟩⟩,rfl⟩
  choose f hf using hm
  have hi : Function.Injective f := by
    intro e g h
    apply Subtype.ext
    have hs : e.val.source=g.val.source := (hf e).symm.trans ((congrArg (fun q : ↥(boundedFamily N kind I φ)=>q.val.val) h).trans (hf g))
    obtain ⟨he,c,d,m,r,hsrc⟩ := Finset.mem_filter.mp e.property
    obtain ⟨hg,_,_,_,_,_⟩ := Finset.mem_filter.mp g.property
    apply LedgerList.filterMap_fiber_unique RawLedgerEntry.boundedSource T.rawLedger T.bounded_ledger_nodup
      (List.mem_toFinset.mp he) (List.mem_toFinset.mp hg) (v:=e.val.source)
    · simp [RawLedgerEntry.boundedSource,hsrc]
    · simp only [RawLedgerEntry.boundedSource]
      rw [←hs,hsrc]
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  exact hc

end STLTableau.Section4.Finiteness
