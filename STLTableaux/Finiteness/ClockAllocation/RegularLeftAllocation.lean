/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.ClockAllocation.UnitResolutionVacancy

/-! Only regular slots receive an actual left role. -/
namespace STLTableau.Section4.SharedSpare
open Finiteness Section3
open TruthPartitionIntervals InputOrigins
open scoped STL
local notation "StateForm" => Section3.StateForm
local notation "TransitionForm" => Section3.TransitionForm
noncomputable section
variable {Clock Var : Type*} [DecidableEq Clock]
variable {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    {N M : StateForm Clock Var} {J H Er : MixedJ Clock Var} {W : Set Clock}
    {owned : OwnedPending J N.resets W} {F : TransitionForm Clock Var}
    {O : InputOrigins σ P α k N} {T : SelectedTree O.eligible O.strictClocks owned H Er}
    {root : Formula Var} {u : Sig root}
variable [Infinite Clock] {v inc : Equiv.Perm Clock}
    {f : SlotFrame (virtual root) N v} {a : Sig root → RootSlot root}
variable (hb : ∀ e ∈ T.rawLedger, e.source.formula ≼ root)
    (hi : SafeNormalization J (.ofState N)) (hl : ∀ l, l ∈ owned.locals ↔ l ∈ N.locals)
    (ha : ∀ u, (a u).1 = u) (hf : ∀ u, a u ∉ SlotFrame.occupied f.role)
    (facts : SelectedOutputFacts owned ∅ O.strictClocks σ P α k H Er F)
variable (hsound : SoundFrame O f inc) (har : ∀ u, (occ f u).card < res u → reg (a u))

/- An actual opening inserts a pending upper obligation, including in the
optional case. Completion must process it on the same left clock. -/
omit [Infinite Clock] in
theorem opening_fires {E : Set (Predicate Clock Var)} {U : Set Clock}
    {R : ClockResetSet Clock} {o : OwnedPending J R W}
    (S : SelectedTree E U o H Er) {c : Clock} {t : TemporalKind}
    {I : TimeInterval} {φ : Formula Var}
    (h : ledgerOpeningLeft S.rawLedger c t I φ) : up S.rawLedger c t I φ := by
  induction S with
  | zero => obtain ⟨e,he,_⟩ := h; cases he
  | required o a tail ih => exact ih h
  | ordinary o a tail ih =>
    obtain ⟨e,he,m,hs,hp⟩ := h
    suffices up tail.rawLedger c t I φ by
      obtain ⟨x,hx,hq⟩ := this
      exact ⟨x,List.mem_cons_of_mem _ hx,hq⟩
    rcases List.mem_cons.mp he with rfl | ht
    · exact need_up tail ⟨_,(ordinary_child_current o a _).mpr (Or.inl hp),Or.inl ⟨m,rfl⟩⟩
    exact ih ⟨e,ht,m,hs,hp⟩
  | optional o a b forced tail ih =>
    obtain ⟨e,he,m,hs,hp⟩ := h
    suffices up tail.rawLedger c t I φ by
      obtain ⟨x,hx,hq⟩ := this
      exact ⟨x,List.mem_cons_of_mem _ hx,hq⟩
    rcases List.mem_cons.mp he with rfl | ht
    · exact need_up tail ⟨_,(ordinary_child_current _ b _).mpr (Or.inl hp),Or.inl ⟨m,rfl⟩⟩
    exact ih ⟨e,ht,m,hs,hp⟩

/- If a live pair existed, uniqueness of the upper event would force its
input left clock to be the fresh opening name. This is precisely the
no-active case of SoundFrame.room, not an unconditional vacancy claim. -/
include hi hl facts hsound har in
theorem advance_left (vac : UnitCase.Vacant O f) (hin : LeftOK f.role) :
    LeftOK (retrospectiveRoleMap root T f a) := by
  intro c s h
  have role := (retrospectiveRoleMap_iff root T hi f a c s 0).1 h
  generalize hr : (0 : Fin 3) = j at role
  cases role with
  | input c s r h => rw [←hr] at h; exact hin _ _ h
  | opening event he m sig hs hp =>
    have fired : Fired T sig event.x :=
      opening_fires T ⟨_,T.usedNameEvents_ledger he,m,hs,hp⟩
    have lit := fired_lit hl facts fired
    have none : ∀ d, ¬active O sig d := by
      rintro d ⟨z,hz⟩
      have eq := fired_unique hl fired (live_fire hl hz)
      obtain ⟨t,q,_,hcl,_,_⟩ := live_role f hz
      apply T.used_event_outside_input hi he
      rw [eq]
      exact (f.domain _).mpr ⟨t,0,hcl⟩
    apply har
    by_cases big : 2 ≤ res sig
    · exact hsound.room sig big lit none
    exact vac sig (by omega) lit none
  | upper => exact False.elim (alternateRight_ne_zero _ _ hr.symm)

end
end STLTableau.Section4.SharedSpare
