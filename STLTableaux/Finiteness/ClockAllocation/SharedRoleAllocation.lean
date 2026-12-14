/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Inventory.SharedSlotPalette
import STLTableaux.Finiteness.ClockAllocation.SelectedSuccessorFrame

/-! Allocate the new right endpoint from the matching bank. Only actual
input names block reuse, including guards and resets. The upper-event
uniqueness proof rules out collisions among simultaneous requests. -/
namespace STLTableau.Section4.SharedSpare
open Finiteness Section3
open scoped STL
local notation "StateForm" => Section3.StateForm
local notation "TransitionForm" => Section3.TransitionForm
noncomputable section
variable {Clock Var : Type*} {root : Formula Var}
variable [Infinite Clock]
variable {N : StateForm Clock Var} {v inc : Equiv.Perm Clock}
def group (f : SlotFrame (virtual root) N v) (s : RootSlot root) : Finset (RootSlot root) := by
  classical
  exact (SlotFrame.occupied f.role).filter fun t => t.1 = s.1 ∧ bank t = bank s

theorem group_lt (f : SlotFrame (virtual root) N v) (s : RootSlot root) :
    (group f s).card < width s := by
  classical
  have h₁ : (group f s).card ≤ res s.1 := by
    refine le_trans (Finset.card_le_card ?_) (f.occupied_bound s.1.val.1 s.1.val.2.1 s.1.val.2.2)
    intro t ht
    obtain ⟨ho, he, _⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨ho, ?_⟩
    change t.1.val.1 = _ ∧ t.1.val.2.1 = _ ∧ t.1.val.2.2 = _
    rw [he]
    exact ⟨rfl,rfl,rfl⟩
  have h₂ : (group f s).card ≤ min 3 (res s.1 + 1 - 3 * bank s) := by
    let g := fun t : RootSlot root => t.2.val - 3 * bank s
    rw [← Finset.card_range (min _ _)]
    apply Finset.card_le_card_of_injOn g
    · intro t ht
      obtain ⟨_, he, hb⟩ := Finset.mem_filter.mp ht
      have ht' : t.2.val < res s.1 + 1 := by rw [← he]; exact t.2.isLt
      change t.2.val / 3 = bank s at hb
      apply Finset.mem_range.mpr
      unfold g
      omega
    · rintro ⟨u,i⟩ hi ⟨w,j⟩ hj heq
      obtain ⟨_, hu, hb⟩ := Finset.mem_filter.mp hi
      obtain ⟨_, hw, hc⟩ := Finset.mem_filter.mp hj
      change u = s.1 at hu
      change w = s.1 at hw
      subst u; subst w
      change i.val / 3 = bank s at hb
      change j.val / 3 = bank s at hc
      change i.val - 3 * bank s = j.val - 3 * bank s at heq
      have : i = j := Fin.ext (by omega)
      rw [this]
  exact lt_of_le_of_lt (le_min h₁ h₂) (width_bounds s).1

/-- Even guard-only names are counted. Input right uniqueness supplies
one blocking value per occupied slot; the next step may choose any hole. -/
theorem spare (f : SlotFrame (virtual root) N v) (hf : Realizes f.role inc)
    (s : RootSlot root) :
    ∃ j < width s, ∀ c ∈ (TransitionForm.ofState N).allClocks, right s j ≠ inc c := by
  classical
  have rep (t : RootSlot root) : ∃ x : Clock,
      ∀ c r, f.role c = some (t,r) → r ≠ 0 → inc c = x := by
    by_cases h : ∃ c r, f.role c = some (t,r) ∧ r ≠ 0
    · obtain ⟨c,r,hr,hn⟩ := h
      refine ⟨inc c, ?_⟩
      intro d q hq hm
      have he : q = r := by
        by_contra ne
        apply f.right_unique t
        rcases (show q = 1 ∨ q = 2 by omega) with h1 | h2
        · have : r = 2 := by omega
          subst q; subst r
          exact ⟨⟨d,hq⟩,⟨c,hr⟩⟩
        · have : r = 1 := by omega
          subst q; subst r
          exact ⟨⟨c,hr⟩,⟨d,hq⟩⟩
      subst q
      rw [f.injective d c t r hq hr]
    · exact ⟨left s,fun c r hr hn => False.elim (h ⟨c,r,hr,hn⟩)⟩
  choose block hb using rep
  by_contra! h
  have sub : (Finset.range (width s)).image (right (Clock := Clock) s) ⊆
      (group f s).image block := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c,hc,he⟩ := h j (Finset.mem_range.mp hj)
    obtain ⟨t,r,hr⟩ := (f.domain c).mp hc
    have hfit := hf c t r hr
    unfold Fits at hfit
    split at hfit
    · exact False.elim (lr t s j (hfit.symm.trans he.symm))
    · rename_i hn
      obtain ⟨k,_,hk⟩ := hfit
      have hpair := right_eq (hk.symm.trans he.symm)
      refine Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨?_,hpair.1,hpair.2.1⟩,
        (hb t c r hr hn).symm.trans he.symm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,r,hr⟩
  have hi : Set.InjOn (right (Clock := Clock) s) (Finset.range (width s) : Set ℕ) := by
    intro i hi j hj he
    simpa only [Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using (right_eq he).2.2
  have hc := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_image_of_injOn hi, Finset.card_range] at hc
  exact (Nat.not_lt_of_ge hc) (group_lt f s)

section Step
variable [DecidableEq Clock] {J H Er : MixedJ Clock Var} {W : Set Clock}
    {owned : OwnedPending J N.resets W}
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    {O : InputOrigins σ P α k N}
    {T : SelectedTree O.eligible O.strictClocks owned H Er}
    {frame : SlotFrame (virtual root) N v}
    {openSlot : Sig root → RootSlot root}

/-- A fresh nonleft role comes from the unique upper expansion of its
signature, including the forced expansion after an optional merge. -/
theorem fresh_event
    (hBelow : ∀ e ∈ T.rawLedger, e.source.formula ≼ root)
    (hInput : SafeNormalization J (.ofState N))
    (hLocal : ∀ l, l ∈ owned.locals ↔ l ∈ N.locals)
    (hFamily : ∀ u, SlotFrame.slotFamily (virtual (Clock := Clock) root) (openSlot u) = u.val)
    {c : Clock} {s : RootSlot root} {r : Fin 3}
    (h : RetrospectiveRole root T frame openSlot c s r)
    (hc : c ∉ (TransitionForm.ofState N).allClocks) (hr : r ≠ 0) :
    r = alternateRight frame.role s ∧
    ∃ a ∈ upperFamilyEvents T.rawLedger s.1.val.1 s.1.val.2.1 s.1.val.2.2,
      ∃ d m, a.source = .upper d m s.1.val.1 s.1.val.2.1 s.1.val.2.2 ∧
        RetrospectiveLeft root T frame openSlot d s := by
  classical
  cases h with
  | input x u i hi => exact False.elim (hc ((frame.domain c).2 ⟨s,r,hi⟩))
  | opening => exact False.elim (hr rfl)
  | upper e he d m kind I φ hs t hl =>
    have hm := T.usedNameEvents_ledger he
    obtain ⟨u,hu,hf⟩ := T.ledger_clocked_left_coverage O root hBelow hLocal frame openSlot
      hFamily _ hm d kind I φ (Or.inl ⟨m,hs⟩)
    have ht := RetrospectiveLeft.functional_of_eq hInput hl hu rfl
    subst u
    change s.1.val = (kind,I,φ) at hf
    have hs' : e.toRawLedgerEntry.source =
        .upper d m s.1.val.1 s.1.val.2.1 s.1.val.2.2 := by rw [hf]; exact hs
    exact ⟨rfl,_,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm,d,m,hs'⟩,d,m,hs',hl⟩

theorem fresh_unique
    (hBelow : ∀ e ∈ T.rawLedger, e.source.formula ≼ root)
    (hInput : SafeNormalization J (.ofState N))
    (hLocal : ∀ l, l ∈ owned.locals ↔ l ∈ N.locals)
    (hFamily : ∀ u, SlotFrame.slotFamily (virtual (Clock := Clock) root) (openSlot u) = u.val)
    (hnew : Function.Injective openSlot)
    (hfree : ∀ u, openSlot u ∉ SlotFrame.occupied frame.role)
    {c d : Clock} {s t : RootSlot root} {r q : Fin 3}
    (h : RetrospectiveRole root T frame openSlot c s r)
    (g : RetrospectiveRole root T frame openSlot d t q)
    (hc : c ∉ (TransitionForm.ofState N).allClocks)
    (hd : d ∉ (TransitionForm.ofState N).allClocks)
    (hr : r ≠ 0) (hq : q ≠ 0) (hu : s.1 = t.1) : c = d := by
  obtain ⟨er,a,ha,i,m,hi,hsi⟩ := fresh_event hBelow hInput hLocal hFamily h hc hr
  obtain ⟨eq',b,hb,j,n,hj,htj⟩ := fresh_event hBelow hInput hLocal hFamily g hd hq
  rw [← hu] at hb hj
  have hab := Finset.card_le_one.mp
    (T.upperFamilyEvents_card_le_one O hLocal s.1.val.1 s.1.val.2.1 s.1.val.2.2) a ha b hb
  subst b
  have he := (Predicate.upper.inj (hi.symm.trans hj)).1
  have hs := RetrospectiveLeft.functional_of_eq hInput hsi htj he
  exact RetrospectiveRole.injective_of_eq hnew hfree h g (by rw [er,eq',hs])

/-- Physical assignment for an entire selected step. Keep every incoming
name, even in guards/resets, and assign new right names from shared banks. -/
theorem physical
    (hBelow : ∀ e ∈ T.rawLedger, e.source.formula ≼ root)
    (hInput : SafeNormalization J (.ofState N))
    (hLocal : ∀ l, l ∈ owned.locals ↔ l ∈ N.locals)
    (hFamily : ∀ u, SlotFrame.slotFamily (virtual (Clock := Clock) root) (openSlot u) = u.val)
    (hnew : Function.Injective openSlot)
    (hfree : ∀ u, openSlot u ∉ SlotFrame.occupied frame.role)
    (hf : Realizes frame.role inc) :
    ∃ e : Equiv.Perm Clock, Realizes (retrospectiveRoleMap root T frame openSlot) e ∧
      ∀ c ∈ (TransitionForm.ofState N).allClocks, e c = inc c := by
  classical
  let A := (TransitionForm.ofState N).allClocks
  let B := A ∪ {c | c ∈ T.usedFreshClocks}
  let alloc : RoleAllocation (Slot := RootSlot root) B :=
    T.roleAllocation O root hBelow hInput hLocal frame openSlot hFamily hnew hfree
  have hfin : B.Finite := (TransitionForm.ofState N).allClocks_finite.union
    (by simpa only [List.coe_toFinset] using T.usedFreshClocks.toFinset.finite_toSet)
  letI := hfin.fintype
  choose j hw havoid using spare frame hf
  have hp (c : B) : ∃ a : RootSlot root × Fin 3, alloc.role c.val = some a := by
    obtain ⟨s,r,h⟩ := (alloc.domain c).mp c.property
    exact ⟨(s,r),h⟩
  choose pos hpos using hp
  have hret (c : B) : RetrospectiveRole root T frame openSlot c.val (pos c).1 (pos c).2 :=
    (retrospectiveRoleMap_iff root T hInput frame openSlot _ _ _).mp (hpos c)
  have old (c : B) (hc : c.val ∈ A) : Fits (pos c).1 (pos c).2 (inc c.val) := by
    obtain ⟨s,r,hr⟩ := (frame.domain c).mp hc
    have he : pos c = (s,r) := Option.some.inj ((hpos c).symm.trans
      (retrospectiveRoleMap_input root T hInput frame openSlot hr))
    rw [he]
    exact hf c s r hr
  let pick := fun s : RootSlot root => right (Clock := Clock) s (j s)
  let target := fun c : B => if c.val ∈ A then inc c.val else
      if (pos c).2 = 0 then left (pos c).1 else pick (pos c).1
  have hfit (c : B) : Fits (pos c).1 (pos c).2 (target c) := by
    unfold target
    split
    · exact old c ‹_›
    · unfold Fits
      split
      · rfl
      · exact ⟨_,hw _,rfl⟩
  have mix (c d : B) (hc : c.val ∉ A) (hd : d.val ∈ A)
      (he : target c = target d) : False := by
    simp only [target,if_neg hc,if_pos hd] at he
    split at he
    · rename_i hz
      have ho := old d hd
      unfold Fits at ho
      split at ho
      · rename_i hq
        have hs := left_inj (he.trans ho)
        have heq := RetrospectiveRole.injective_of_eq hnew hfree (hret c) (hret d)
          (Prod.ext hs (hz.trans hq.symm))
        exact hc (heq.symm ▸ hd)
      · obtain ⟨k,_,hk⟩ := ho
        exact lr _ _ _ (he.trans hk)
    · exact havoid _ d hd he
  have inj : Function.Injective target := by
    intro c d he
    by_cases hc : c.val ∈ A
    · by_cases hd : d.val ∈ A
      · simp only [target,if_pos hc,if_pos hd] at he
        exact Subtype.ext (inc.injective he)
      · exact False.elim (mix d c hd hc he.symm)
    by_cases hd : d.val ∈ A
    · exact False.elim (mix c d hc hd he)
    simp only [target,if_neg hc,if_neg hd] at he
    split at he <;> split at he
    · rename_i hr hq
      exact Subtype.ext (RetrospectiveRole.injective_of_eq hnew hfree (hret c) (hret d)
        (Prod.ext (left_inj he) (hr.trans hq.symm)))
    · exact False.elim (lr _ _ _ he)
    · exact False.elim (lr _ _ _ he.symm)
    · rename_i hr hq
      exact Subtype.ext (fresh_unique hBelow hInput hLocal hFamily hnew hfree
        (hret c) (hret d) hc hd hr hq (right_eq he).1)
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair (fun c : B => c.val) target
    Subtype.val_injective inj
  refine ⟨e,?_,?_⟩
  · intro x s r hr
    let c : B := ⟨x,(alloc.domain x).mpr ⟨s,r,hr⟩⟩
    have h := hfit c
    have heq : pos c = (s,r) := Option.some.inj ((hpos c).symm.trans hr)
    rw [heq,← he c] at h
    exact h
  · intro x hx
    exact (he ⟨x,Or.inl hx⟩).trans (if_pos hx)

end Step

end
end STLTableau.Section4.SharedSpare
