/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.ClockAllocation.SelectedUpperEvents

/-! Record physical clock names, room to open and the phase of active rights. -/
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

def reg (s : RootSlot root) := s.2.val < res s.1
def occ (f : SlotFrame (virtual root) N v) (u : Sig root) :=
  SlotFrame.occupiedFamily (virtual root) f.role u.val.1 u.val.2.1 u.val.2.2
def active (O : InputOrigins σ P α k N) (u : Sig root) (d : Clock) := ∃ c, Live O u c d
/-- The last right clock is in the input exactly for a live endpoint
in the non-requesting phase. Guard-only endpoints are also tracked. -/
structure SoundFrame (O : InputOrigins σ P α k N) (f : SlotFrame (virtual root) N v)
    (inc : Equiv.Perm Clock) : Prop where
  fit : Realizes f.role inc
  room : ∀ u, 2 ≤ res u → Lit σ P k u → (∀ d, ¬active O u d) → (occ f u).card < res u
  valid : ∀ d s r, f.role d = some (s,r) → r ≠ 0 → 2 ≤ res s.1 →
    reg s ∧ (inc d = D (other s) ↔ active O s.1 d ∧ ¬ phase σ P k s.1)

omit [DecidableEq Clock] in
theorem dinj {s t : RootSlot root} (h : D (Clock := Clock) s = D t) : s = t :=
  (Prod.mk.inj ((code root).injective h)).1
omit [DecidableEq Clock] in
theorem linj {s t : RootSlot root} (h : L (Clock := Clock) s = L t) : s = t :=
  (Prod.mk.inj ((code root).injective h)).1
omit [DecidableEq Clock] in
theorem sep {s t : RootSlot root} {x : Clock} (h : Pool t x) : L s ≠ x := by
  rcases h with rfl|rfl <;> intro he <;> cases (Prod.mk.inj ((code root).injective he)).2
omit [DecidableEq Clock] in
theorem sig_eq {s t : RootSlot root} {x : Clock} (h : Pool s x) (g : Pool t x) :
    s.1 = t.1 := by
  rcases h with rfl|rfl <;> rcases g with g|g <;> (have hx := congrArg Sigma.fst (dinj g); exact hx)
omit [DecidableEq Clock] in
theorem diff {s t : RootSlot root} (ht : reg t) (hs : reg s) : D (Clock := Clock) (other s) ≠ D t := by
  intro h
  have e := congrArg (fun x : RootSlot root => x.2.val) (dinj h)
  have z : s.1 = t.1 := by have hx := congrArg Sigma.fst (dinj h); exact hx
  simp only [other,if_pos (show s.2.val < res s.1 from hs),Fin.val_last] at e
  change res s.1 = t.2.val at e
  unfold reg at ht; have hz := congrArg res z; omega

omit [DecidableEq Clock] in
theorem right_one {x y : Clock} {s : RootSlot root} {r q : Fin 3}
    (hx : f.role x = some (s,r)) (hy : f.role y = some (s,q)) (hr : r≠0) (hq : q≠0) :
    x = y := by
  by_cases he : r = q
  · subst q; exact f.injective x y s r hx hy
  exfalso; apply f.right_unique s
  rcases (show (r=1 ∧ q=2) ∨ (r=2 ∧ q=1) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  · exact ⟨⟨y,hy⟩,⟨x,hx⟩⟩

omit [DecidableEq Clock] in
theorem role_mem {d : Clock} {s : RootSlot root} {r : Fin 3}
    (h : f.role d = some (s,r)) : s ∈ occ f s.1 := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,d,r,h⟩,rfl,rfl,rfl⟩

theorem live_role {c d : Clock} (f : SlotFrame (virtual root) N v) (h : Live O u c d) :
    ∃ s r, s.1 = u ∧ f.role c = some (s,0) ∧ f.role d = some (s,r) ∧ r ≠ 0 := by
  obtain ⟨m,b,q,eq,_⟩ := h
  have hp := q.property.1
  rw [eq] at hp
  obtain ⟨s,r,hz,hc,hd,hk,hI,hφ⟩ := f.predicates _ hp
  exact ⟨s,r,Subtype.ext (Prod.ext hk.symm (Prod.ext hI.symm hφ.symm)),hc,hd,by omega⟩

omit [DecidableEq Clock] in
theorem choose_slots (f : SlotFrame (virtual root) N v) :
    ∃ a : Sig root → RootSlot root, (∀ u, (a u).1 = u) ∧
      (∀ u, a u ∉ SlotFrame.occupied f.role) ∧
      ∀ u, (occ f u).card < res u → reg (a u) := by
  classical
  have cap : ∀ u ∈ rootTemporalSignatures root, temporalOriginCap u.2.1 + 1 ≤
      (SlotFrame.familySlots (virtual (Clock := Clock) root) u.1 u.2.1 u.2.2).card :=
    fun u hu => (rootSlot_family_card root u.1 u.2.1 u.2.2 hu).symm.le
  obtain ⟨b,_,h⟩ := f.exists_opening_slots root cap
  have aux (u : Sig root) : ∃ s : RootSlot root, s.1 = u ∧ s ∉ SlotFrame.occupied f.role ∧
      ((occ f u).card < res u → reg s) := by
    by_cases ho : (occ f u).card < res u
    · let pick := fun i : Fin (res u) => (⟨u,i.castSucc⟩ : RootSlot root)
      have inj : Function.Injective pick := by
        intro i j he
        exact Fin.ext (congrArg (fun x : RootSlot root => x.2.val) he)
      by_contra! hn
      have sub : Finset.univ.image pick ⊆ occ f u := by
        intro x hx
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        have hocc : pick i ∈ SlotFrame.occupied f.role := by
          by_contra he
          exact (hn _ rfl he).2 i.isLt
        exact Finset.mem_filter.mpr ⟨hocc,rfl,rfl,rfl⟩
      have hc := Finset.card_le_card sub
      rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at hc
      omega
    · exact ⟨b u,Subtype.ext (h u).1,(h u).2, fun h' => (ho h').elim⟩
  choose a ha hf hr using aux
  exact ⟨a,ha,hf,hr⟩

omit [DecidableEq Clock] in
theorem small_pick (h : Realizes f.role inc) (s : RootSlot root) (hs : ¬ 2 ≤ res s.1) :
    ∃ y : Clock, Pool s y ∧ ∀ x ∈ (TransitionForm.ofState N).allClocks, y ≠ inc x := by
  classical
  have cap : (occ f s.1).card ≤ 1 :=
    (f.occupied_bound _ _ _).trans (show res s.1 ≤ 1 by omega)
  have block {x : Clock} (hx : x ∈ (TransitionForm.ofState N).allClocks) (hy : Pool s (inc x)) :
      ∃ t r, f.role x = some (t,r) ∧ r ≠ 0 ∧ t ∈ occ f s.1 := by
    obtain ⟨t,r,hr⟩ := (f.domain x).mp hx
    have hh := h _ _ _ hr
    unfold Fits at hh; split at hh
    · exact False.elim (sep hy hh.symm)
    · have ht := role_mem hr
      rw [sig_eq hh hy] at ht
      exact ⟨_,_,hr,by assumption,ht⟩
  by_contra! hn
  obtain ⟨x,hx,h1⟩ := hn (D s) (.inl rfl)
  obtain ⟨y,hy,h2⟩ := hn (D (other s)) (.inr rfl)
  obtain ⟨t,r,ht,hr,ht'⟩ := block hx (.inl h1.symm)
  obtain ⟨w,q,hw,hq,hw'⟩ := block hy (.inr h2.symm)
  have he := Finset.card_le_one.mp cap _ ht' _ hw'
  subst w
  have hxy := right_one ht hw hr hq
  subst y
  have he := congrArg (fun x : RootSlot root => x.2.val) (dinj (h1.trans h2.symm))
  have pos : 1 ≤ res s.1 := interval_resolution_pos _
  have hv : s.2.val < res s.1 + 1 := s.2.isLt
  by_cases hh : s.2.val < res s.1
  · have ee : s.2.val = res s.1 := by simp only [other,if_pos hh,Fin.val_last] at he; exact he
    omega
  · have ee : s.2.val = 0 := by simpa only [other,if_neg hh,Fin.val_zero] using he
    omega

end
end STLTableau.Section4.SharedSpare

/-! Check that the prescribed name is free in the full input support. -/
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

omit [DecidableEq Clock] in
theorem family_of (ha : ∀ u, (a u).1 = u) :
    ∀ u, SlotFrame.slotFamily (virtual (Clock := Clock) root) (a u) = u.val :=
  fun u => congrArg Subtype.val (ha u)

theorem inj_of (ha : ∀ u, (a u).1 = u) : Function.Injective a :=
  fun u w h => (ha u).symm.trans ((congrArg Sigma.fst h).trans (ha w))

def selectRight (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (k : STLTableau.Judgement.Position P)
    (s : RootSlot root) : Clock := by
  classical
  exact if phase σ P k s.1 then D (other s) else D s

omit [DecidableEq Clock] in
theorem sel_pool (s : RootSlot root) : Pool s (selectRight (Clock := Clock) σ P k s) := by
  unfold selectRight; split <;> [exact .inr rfl; exact .inl rfl]

omit [DecidableEq Clock] in
theorem sel_alt {s : RootSlot root} (hr : reg s) :
    selectRight (Clock := Clock) σ P k s = D (other s) ↔ phase σ P k s.1 := by
  unfold selectRight; split
  · simp_all
  · exact iff_of_false (Ne.symm (diff hr hr)) (by assumption)

include hb hi hl ha hf facts hsound har in
set_option maxHeartbeats 1800000 in
theorem request {x : Clock} {s : RootSlot root} {r : Fin 3}
    (hr : RetrospectiveRole root T f a x s r) (hn : r ≠ 0)
    (hx : x ∉ (TransitionForm.ofState N).allClocks) (hs : 2 ≤ res s.1) :
    reg s ∧ ∀ d ∈ (TransitionForm.ofState N).allClocks, selectRight σ P k s ≠ inc d := by
  classical
  obtain ⟨_,e,he,c,m,hc,left⟩ := fresh_event hb hi hl (family_of ha) hr hx hn
  have fired : Fired T s.1 c := ⟨_,List.mem_toFinset.mp (Finset.mem_filter.mp he).1,_,hc⟩
  have aux : reg s ∧ (∀ d q, f.role d = some (s,q) → q ≠ 0 → active O s.1 d) := by
    by_cases hact : ∃ d, active O s.1 d
    · obtain ⟨d,c',hg⟩ := hact
      have hcc := fired_unique hl fired (live_fire hl hg)
      obtain ⟨t,q,_,hcl,hd,hq⟩ := live_role f hg
      have ht : s = t := RetrospectiveLeft.functional_of_eq hi left (.input _ _ hcl) hcc
      have hrole : f.role d = some (s,q) := by rw [ht];exact hd
      refine ⟨(hsound.valid _ _ _ hrole hq hs).1,?_⟩
      intro y i hy hz
      rw [right_one hy hrole hz hq]
      exact ⟨c',hg⟩
    · have ho := hsound.room _ hs (fired_lit hl facts fired) (not_exists.mp hact)
      rcases up_need T fired with ⟨p,hp,hp'⟩ | hop
      · rcases hp' with ⟨b,rfl⟩|⟨h,d,b,q,rfl⟩
        · exact False.elim (O.no_upper _ _ _ _ _ ((hl _).mp hp))
        · exact False.elim (hact ⟨d,c,b,q,h⟩)
      obtain ⟨t,l,hfam⟩ := T.opening_left_coverage root hb f a (family_of ha) c _ _ _ hop
      have heq : s = t := RetrospectiveLeft.functional_of_eq hi left l rfl
      have hh : s = a s.1 := by
        cases l with
        | input c' t' hin =>
          obtain ⟨entry,hm,b,_,hp⟩ := hop
          obtain ⟨evt,hev,_,hex⟩ := T.opening_name_producer hm _ _ _ _ _ hp
          have hevt := T.used_event_outside_input hi hev
          rw [hex] at hevt
          exact (hevt ((f.domain _).2 ⟨_,_,hin⟩)).elim
        | opening event hmem b sig hsrc hp =>
          have hh : sig = s.1 := (ha sig).symm.trans (congrArg Sigma.fst heq.symm)
          exact heq.trans (congrArg a hh)
      refine ⟨hh.symm ▸ har _ ho,?_⟩
      intro d q hd _
      exact False.elim (hf s.1 (by rw [←hh]; exact (Finset.mem_filter.mp (role_mem hd)).1))
  refine ⟨aux.1,?_⟩
  intro d hd eq
  obtain ⟨t,q,hq⟩ := (f.domain _).mp hd
  have hit := hsound.fit _ _ _ hq
  unfold Fits at hit
  split at hit
  · exact sep (sel_pool s) (hit.symm.trans eq.symm)
  rename_i hne
  have sig : t.1 = s.1 := sig_eq hit (eq ▸ sel_pool s : Pool s (inc d))
  have ht := hsound.valid _ _ _ hq hne (by rw [sig]; exact hs)
  by_cases hph : phase σ P k s.1
  · have ealt := (sel_alt (Clock := Clock) aux.1).mpr hph
    have hh := ealt.symm.trans eq
    rcases hit with hh'|hh'
    · exact diff ht.1 aux.1 (hh.trans hh')
    · exact (ht.2.mp hh').2 (sig.symm ▸ hph)
  · have hhome : inc d = D s := eq.symm.trans (by simp [selectRight,hph])
    rcases hit with hh|hh
    · have het := dinj (hh.symm.trans hhome)
      subst t
      exact diff ht.1 aux.1 ((ht.2.mpr ⟨aux.2 _ _ hq hne,hph⟩).symm.trans hhome)
    · exact diff aux.1 ht.1 (hh.symm.trans hhome)

end
end STLTableau.Section4.SharedSpare
