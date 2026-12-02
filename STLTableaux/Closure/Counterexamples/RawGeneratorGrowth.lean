/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Counterexamples.RawAccumulationRules
import STLTableaux.Tableau.Construction.RawGeneratorPath
import STLTableaux.Closure.Correctness.RawFiniteClockAllocation
import STLTableaux.Closure.Support.RawClosureReadiness

/-! Forced accumulation for `(eventually[1,infinity] phi) U phi` while phi
has no current occurrence. No-capture forces a fresh reset name at every
false-prefix successor;
current clock separation is not assumed. -/
namespace STLTableau.Section3.RawAccumulation
open STLTableau.Section4.Finiteness
open RawClosure
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]

private theorem represented {U : TransitionForm Clock Var} (hc : ConcreteMixed.catalogue.IsClosed U)
    {p : Predicate Clock Var} (hp : Local.predicate p ∈ U.current.locals)
    (hr : p.Ready) (hna : ¬ p.IsAtomic) :
    ∃ B, ConcreteMixed.catalogue.Branch p U.current.resets B ∧ SyntacticallySubsumed B U := by
  rcases hc p hp with hn | h
  · obtain ⟨B, hb⟩ := ConcreteMixed.catalogue.branch_exists p hr.admitted hna U.current.resets
    exact (hn ⟨B, hb⟩).elim
  · exact h

omit [DecidableEq Clock] [Infinite Clock] in
private theorem raw_no_body {φ : Formula Var} {U B : TransitionForm Clock Var}
    (hno : Local.predicate (.plain φ) ∉ U.current.locals)
    (hb : SyntacticallySubsumed B U) {J G} (hn : TransitionForm.normalize? J = some G)
    (he : B = G.underReset U.current.resets) : Predicate.plain φ ∉ J.currentPredicates := by
  intro hq
  apply hno
  apply hb.current.locals
  rw [he]
  exact (TransitionForm.normalize_currentPredicates J hn _).2 hq

/-- A live until source must keep its plain eventual source and the until
continuation when its right operand is absent from the closed state. -/
theorem root_forces {φ : Formula Var} {U : TransitionForm Clock Var}
    (closed : ConcreteMixed.catalogue.IsClosed U) (ready : U.Ready)
    (hp : Local.predicate (.plain (root φ)) ∈ U.current.locals)
    (hno : Local.predicate (.plain φ) ∉ U.current.locals) :
    Local.predicate (.plain (eventual φ)) ∈ U.current.locals ∧
      ∃ N, U.nextPart = some N ∧ Local.predicate (.plain (root φ)) ∈ N.locals := by
  obtain ⟨B, hb, hBU⟩ := represented closed hp (ready.1 _ hp)
    (by simp [Predicate.IsAtomic, root, Formula.untimedUntil])
  obtain ⟨J, G, raw, hn, he⟩ := ConcreteMixed.branch_raw_factor hb
  have hJ := root_branch raw rfl (raw_no_body hno hBU hn he)
  subst J
  simp only [TransitionForm.normalize?] at hn
  cases hn
  rw [he] at hBU
  have hevent : Local.predicate (.plain (eventual φ)) ∈ U.current.locals := hBU.current.locals (by
    simp [TransitionForm.underReset, TransitionForm.union, TransitionForm.ofState,
      StateForm.ofLocal, StateForm.union, TransitionForm.ofNextState, StateForm.empty])
  obtain ⟨N, hN, hi, _⟩ := hBU.next _ rfl
  exact ⟨hevent, N, hN, hi.locals rfl⟩

/-- A raw timed opening must be present literally, with its own clock. -/
theorem eventual_forces {φ : Formula Var} {U : TransitionForm Clock Var}
    (closed : ConcreteMixed.catalogue.IsClosed U) (ready : U.Ready)
    (hp : Local.predicate (.plain (eventual φ)) ∈ U.current.locals) :
    ∃ c b, Local.predicate (.upper c b .eventually (.unbounded 1) φ) ∈ U.current.locals := by
  obtain ⟨B, hb, hBU⟩ := represented closed hp (ready.1 _ hp)
    (by simp [Predicate.IsAtomic, eventual, Formula.eventually])
  obtain ⟨J, G, raw, hn, he⟩ := ConcreteMixed.branch_raw_factor hb
  obtain ⟨c, b, hJ⟩ := eventual_branch raw rfl
  subst J
  exact ⟨c, b, hBU.current.locals (by
    rw [he]
    apply (TransitionForm.normalize_currentPredicates _ hn _).2
    simp [Judgement.currentPredicates])⟩

/-- Every old bounded eventual obligation survives unchanged in the actual
next generator until its unclocked body is available. -/
theorem bounded_forces {φ : Formula Var} {U : TransitionForm Clock Var}
    (closed : ConcreteMixed.catalogue.IsClosed U) (ready : U.Ready)
    {c d : Clock} {b q : Marker}
    (hp : Local.predicate (.bounded c d b q .eventually (.unbounded 1) φ) ∈ U.current.locals)
    (hno : Local.predicate (.plain φ) ∉ U.current.locals) :
    ∃ N, U.nextPart = some N ∧
      Local.predicate (.bounded c d b q .eventually (.unbounded 1) φ) ∈ N.locals ∧
      Disjoint N.resets.clocks (clocks (.bounded c d b q .eventually (.unbounded 1) φ)) := by
  obtain ⟨B, hb, hBU⟩ := represented closed hp (ready.1 _ hp) (by simp [Predicate.IsAtomic])
  obtain ⟨J, G, raw, hn, he⟩ := ConcreteMixed.branch_raw_factor hb
  obtain ⟨m, hJ⟩ := bounded_branch raw rfl (raw_no_body hno hBU hn he)
  subst J
  simp only [TransitionForm.normalize?] at hn
  cases hn
  rw [he] at hBU
  obtain ⟨N, hN, hi, hfree⟩ := hBU.next _ rfl
  refine ⟨N, hN, hi.locals (Or.inr rfl), hfree.mono_right ?_⟩
  intro x hx
  refine ⟨?_, ?_⟩
  · exact local_predicate_support (S := (Section3.StateForm.ofLocal (.marker m)).union
      (Section3.StateForm.ofLocal (.predicate (.bounded c d b q .eventually (.unbounded 1) φ))))
      (Or.inr rfl) hx
  · rintro ⟨v, hv⟩
    cases hv

/-- The new upper source also produces a bounded eventual obligation. -/
theorem upper_forces {φ : Formula Var} {U : TransitionForm Clock Var}
    (closed : ConcreteMixed.catalogue.IsClosed U) (ready : U.Ready)
    {c : Clock} {b : Marker}
    (hp : Local.predicate (.upper c b .eventually (.unbounded 1) φ) ∈ U.current.locals)
    (hno : Local.predicate (.plain φ) ∉ U.current.locals) :
    ∃ N d q, U.nextPart = some N ∧
      Local.predicate (.bounded c d b q .eventually (.unbounded 1) φ) ∈ N.locals ∧
      N.resets.value d = some 0 := by
  obtain ⟨B, hb, hBU⟩ := represented closed hp (ready.1 _ hp) (by simp [Predicate.IsAtomic])
  obtain ⟨J, G, raw, hn, he⟩ := ConcreteMixed.branch_raw_factor hb
  obtain ⟨d, m, hJ⟩ := upper_branch raw rfl (raw_no_body hno hBU hn he)
  subst J
  simp only [TransitionForm.normalize?] at hn
  cases hn
  rw [he] at hBU
  obtain ⟨N, hN, hi, _⟩ := hBU.next _ rfl
  exact ⟨N, d, m.complement, hN,
    hi.locals (Or.inl rfl), hi.resets d 0 (by
      change ((ClockResetSet.empty.union ClockResetSet.empty).union
        (ClockResetSet.singleton d 0)).value d = some 0
      simp only [ClockResetSet.union, ClockResetSet.empty, ClockResetSet.singleton, ite_true])⟩
/-- Right clocks naming outstanding obligations, compared by syntactic equality. -/
def Carries (φ : Formula Var) (S : StateForm Clock Var) (C : Finset Clock) : Prop :=
  ∀ d ∈ C, ∃ c b q,
    Local.predicate (.bounded c d b q .eventually (.unbounded 1) φ) ∈ S.locals

/-- One more distinct clock is forced at each successor while the body is
absent. No-capture alone forces freshness; no separation assumption is used.
Every old clocked predicate is preserved exactly. -/
theorem closed_growth {φ : Formula Var} {S : StateForm Clock Var}
    {U : TransitionForm Clock Var} (closed : ConcreteMixed.catalogue.IsClosed U)
    (ready : U.Ready) (hs : SyntacticallySubsumed (.ofState S) U)
    (hr : Local.predicate (.plain (root φ)) ∈ S.locals)
    (hno : Local.predicate (.plain φ) ∉ U.current.locals)
    (C : Finset Clock) (hC : Carries φ S C) :
    ∃ N C', U.nextPart = some N ∧
      Local.predicate (.plain (root φ)) ∈ N.locals ∧ Carries φ N C' ∧ C'.card = C.card + 1 := by
  obtain ⟨he, N, hn, hrN⟩ := root_forces closed ready (hs.current.locals hr) hno
  obtain ⟨c, b, hc⟩ := eventual_forces closed ready he
  obtain ⟨M, d, q, hm, hpM, hdreset⟩ := upper_forces closed ready hc hno
  have hMN : M = N := Option.some.inj (hm.symm.trans hn)
  subst M
  have hdf : d ∉ C := by
    intro hdC
    obtain ⟨c', b', q', hp'⟩ := hC d hdC
    obtain ⟨M, hm, _, hfree⟩ := bounded_forces closed ready (hs.current.locals hp') hno
    have he : M = N := Option.some.inj (hm.symm.trans hn)
    subst M
    exact Set.disjoint_left.1 hfree ⟨0, hdreset⟩
      (by simp [clocks, Judgement.freeClocks])
  refine ⟨N, insert d C, hn, hrN, ?_, Finset.card_insert_of_notMem hdf⟩
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact ⟨c, b, q, hpM⟩
  · obtain ⟨c', b', q', hp'⟩ := hC a ha
    obtain ⟨M, hm, hpM, _⟩ := bounded_forces closed ready (hs.current.locals hp') hno
    have he : M = N := Option.some.inj (hm.symm.trans hn)
    subst M
    exact ⟨c', b', q', hpM⟩

end STLTableau.Section3.RawAccumulation
