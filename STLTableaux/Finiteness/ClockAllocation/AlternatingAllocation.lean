/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.ClockAllocation.AlternatingFrame
import STLTableaux.Finiteness.ClockAllocation.SelectedOpeningBound

/-! Extend the incoming assignment injectively, fixing all input names. -/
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

def NewRight (T : SelectedTree O.eligible O.strictClocks owned H Er)
    (f : SlotFrame (virtual root) N v) (a : Sig root → RootSlot root) (e : Equiv.Perm Clock) :=
    ∀ x s r, RetrospectiveRole root T f a x s r → r ≠ 0 →
      x ∉ (TransitionForm.ofState N).allClocks → 2 ≤ res s.1 →
      reg s ∧ e x = selectRight σ P k s

include hb hi hl ha hf facts hsound har in
set_option maxHeartbeats 1800000 in
theorem physical :
    ∃ e : Equiv.Perm Clock, Realizes (retrospectiveRoleMap root T f a) e ∧
      (∀ c ∈ (TransitionForm.ofState N).allClocks, e c = inc c) ∧ NewRight T f a e := by
  classical
  have hFamily := family_of (Clock := Clock) ha
  have hnew := inj_of ha
  let A := (TransitionForm.ofState N).allClocks
  let B := A ∪ {c | c ∈ T.usedFreshClocks}
  let alloc : RoleAllocation (Slot := RootSlot root) B :=
    T.roleAllocation O root hb hi hl f a hFamily hnew hf
  have hfin : B.Finite := (TransitionForm.ofState N).allClocks_finite.union
    (by simpa only [List.coe_toFinset] using T.usedFreshClocks.toFinset.finite_toSet)
  letI := hfin.fintype
  have avail (s : RootSlot root) : ∃ y : Clock, Pool s y ∧
      (2 ≤ res s.1 → y = selectRight σ P k s) ∧
      (¬ 2 ≤ res s.1 → ∀ x ∈ A, y ≠ inc x) := by
    by_cases hs : 2 ≤ res s.1
    · exact ⟨_,sel_pool s,fun _ => rfl,fun h => (h hs).elim⟩
    obtain ⟨y,hp,hv⟩ := small_pick hsound.fit s hs
    exact ⟨y,hp,fun h => (hs h).elim,fun _ => hv⟩
  choose pick hw hsel havoid using avail
  have hp (c : B) : ∃ a : RootSlot root × Fin 3, alloc.role c.val = some a := by
    obtain ⟨s,r,h⟩ := (alloc.domain c).mp c.property
    exact ⟨(s,r),h⟩
  choose pos hpos using hp
  have hret (c : B) : RetrospectiveRole root T f a c.val (pos c).1 (pos c).2 :=
    (retrospectiveRoleMap_iff root T hi f a _ _ _).mp (hpos c)
  have old (c : B) (hc : c.val ∈ A) : Fits (pos c).1 (pos c).2 (inc c.val) := by
    obtain ⟨s,r,hr⟩ := (f.domain c).mp hc
    have he : pos c = (s,r) := Option.some.inj ((hpos c).symm.trans
      (retrospectiveRoleMap_input root T hi f a hr))
    rw [he]
    exact hsound.fit c s r hr
  let target := fun c : B => if c.val ∈ A then inc c.val else
      if (pos c).2 = 0 then L (pos c).1 else pick (pos c).1
  have hfit (c : B) : Fits (pos c).1 (pos c).2 (target c) := by
    unfold target
    split
    · exact old c ‹_›
    · unfold Fits
      split
      · rfl
      · exact hw _
  have mix (c d : B) (hc : c.val ∉ A) (hd : d.val ∈ A)
      (he : target c = target d) : False := by
    simp only [target,if_neg hc,if_pos hd] at he
    split at he
    · rename_i hz
      have ho := old d hd
      unfold Fits at ho
      split at ho
      · rename_i hq
        have hs := linj (he.trans ho)
        have heq := RetrospectiveRole.injective_of_eq hnew hf (hret c) (hret d)
          (Prod.ext hs (hz.trans hq.symm))
        exact hc (heq.symm ▸ hd)
      · exact sep ho he
    · rename_i hr
      by_cases hs : 2 ≤ res (pos c).1.1
      · rw [hsel _ hs] at he
        exact (request hb hi hl ha hf facts hsound har (hret c) hr hc hs).2 d hd he
      exact havoid _ hs d hd he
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
      exact Subtype.ext (RetrospectiveRole.injective_of_eq hnew hf (hret c) (hret d)
        (Prod.ext (linj he) (hr.trans hq.symm)))
    · exact False.elim (sep (hw _) he)
    · exact False.elim (sep (hw _) he.symm)
    · rename_i hr hq
      exact Subtype.ext (fresh_unique hb hi hl hFamily hnew hf
        (hret c) (hret d) hc hd hr hq (sig_eq (hw (pos c).1) (he.symm ▸ hw (pos d).1)))
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair (fun c : B => c.val) target
    Subtype.val_injective inj
  refine ⟨e,?_,?_,?_⟩
  · intro x s r hr
    let c : B := ⟨x,(alloc.domain x).mpr ⟨s,r,hr⟩⟩
    have h := hfit c
    have heq : pos c = (s,r) := Option.some.inj ((hpos c).symm.trans hr)
    rw [heq,← he c] at h
    exact h
  · intro x hx
    exact (he ⟨x,Or.inl hx⟩).trans (if_pos hx)

  · intro x s r hr hn hx hs
    have hm := (retrospectiveRoleMap_iff root T hi f a x s r).mpr hr
    let c : B := ⟨x,(alloc.domain x).mpr ⟨s,r,hm⟩⟩
    have heq : pos c = (s,r) := Option.some.inj ((hpos c).symm.trans hm)
    refine ⟨(request hb hi hl ha hf facts hsound har hr hn hx hs).1,(he c).trans ?_⟩
    simp only [target,show c.val ∉ A from hx,if_false,heq,hn]
    exact hsel _ hs

end
end STLTableau.Section4.SharedSpare

/-! Distinguish inactive carried names from newly eligible right endpoints. -/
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
omit [DecidableEq Clock] [Infinite Clock] in
private theorem next_syntax_subset_body (J : MixedJ Clock Var) (c : Clock)
    (hc : c ∈ nextSyntaxClocks J) : c ∈ syntaxClocks J := by
  have hs : nextSyntaxClocks J ⊆ syntaxClocks J := by
    clear hc
    induction J with
    | terminal | clock | marker | predicate | next => simp [nextSyntaxClocks,syntaxClocks]
    | conj J K ih ik => exact Set.union_subset_union ih ik
    | reset R J ih => exact ih.trans Set.subset_union_right
  exact hs hc

variable (hnil : owned.nextInputs = []) (hk : k.val < P.size) (hn : F.nextPart = some M)

omit [Infinite Clock] in
theorem lit_of_active {d : Clock} (h : active O u d) : Lit σ P k u := by
  obtain ⟨c,m,b,q,he,hk,hc⟩ := h
  have ht := connected_left hc
  rw [he] at ht
  exact ⟨hk,by unfold theta; cases hkind : u.val.1 <;> rw [hkind] at ht <;> exact ht⟩

omit [Infinite Clock] in
theorem live_unique {d c d' c' : Clock} (h : Live O u c d) (h' : Live O u c' d') :
    d = d' := by
  obtain ⟨m,q,h⟩ := h
  obtain ⟨b,z,h'⟩ := h'
  exact (Predicate.bounded.inj (O.eligible_unique_formula h h' (by cases u.val.1 <;> rfl))).2.1

include hi hl hnil facts hk hn in
omit [Infinite Clock] in
theorem after_fire {c : Clock} (hu : 2 ≤ res u)
    (ht : Lit σ P ⟨k.val+1,by omega⟩ u) (h : Fired T u c) :
    ∃ d, Live (O.successor_origins owned T hl hnil facts hk hn) u c d ∧
      d ∉ (TransitionForm.ofState N).allClocks := by
  obtain ⟨d,b,m,hq,hd⟩ := upper_birth hi facts hn ht.choose hu h
  exact ⟨d,born_live hl hnil facts hk hn hq hd ht,hd⟩

include hi hl hnil facts hk hn in
omit [Infinite Clock] in
theorem active_new {d : Clock} (hu : 2 ≤ res u)
    (h : active (O.successor_origins owned T hl hnil facts hk hn) u d) :
    d ∉ (TransitionForm.ofState N).allClocks := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d',hd',hn'⟩ := after_fire (T:=T) hi hl facts hnil hk hn hu
    (lit_of_active ⟨c,hc⟩) (live_born hl hnil facts hk hn hc)
  exact (live_unique hc hd').symm ▸ hn'

include hb hi hl ha hnil facts hn in
theorem carried_inactive {s : RootSlot root} {d : Clock} {r : Fin 3}
    (hd : f.role d = some (s,r)) (hr : r ≠ 0)
    (hm : d ∈ (TransitionForm.ofState M).allClocks) : ¬ active O s.1 d := by
  intro h
  obtain ⟨c,m,b,q,he,hc⟩ := h
  obtain ⟨e,hem,he',hec⟩ := T.next_clock_clocked_ledger_origin hnil facts.1 hn d hm
  have hbody := next_syntax_subset_body _ _ he'
  have hs : d ∈ syntaxClocks (.predicate e.source) := by
    by_contra hno
    obtain ⟨event,hev,_,hx⟩ := T.ledger_body_name_producer hem d hbody hno
    have hh := T.used_event_outside_input hi hev
    rw [hx] at hh
    exact hh ((f.domain d).2 ⟨_,_,hd⟩)
  have hlft (x t I φ) (hclock : ClockedLeft e.source x t I φ) : d ≠ x := by
    obtain ⟨_,hx,_⟩ := T.ledger_clocked_left_coverage O root hb hl f a (family_of ha) e hem x t I φ hclock
    exact hx.nonzero_ne_left hi (.input d s r hd) hr
  rcases hec with ⟨x,b',t,I,φ,hx⟩|⟨x,y,b',z,t,I,φ,hx⟩
  · rw [hx] at hs
    exact hlft _ _ _ _ (.inl ⟨_,hx⟩) hs
  · have hp : Local.predicate e.source ∈ N.locals :=
      (hl _).mp (T.bounded_ledger_origin hem (by rw [hx];trivial))
    rw [hx] at hs
    have hy : d = y := hs.resolve_left (hlft _ _ _ _ (.inr ⟨_,_,_,hx⟩))
    have eq : e.source = q.val := by
      by_contra hh
      refine Set.disjoint_left.mp (O.private_current _ _ hp q.property.1 hh) (show d ∈ _ from ?_) ?_
      · rw [hx];exact Or.inr hy
      · rw [he];exact Or.inr rfl
    exact T.ledger_source_not_eligible hem ⟨q,eq.symm,hc⟩

end
end STLTableau.Section4.SharedSpare

/-! Induction step for SoundFrame. The absence of an upper event required by before_open follows from the successor origins. -/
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

variable (hnil : owned.nextInputs = []) (hk : k.val < P.size) (hn : F.nextPart = some M)
    {v' e : Equiv.Perm Clock} (g : SlotFrame (virtual root) M v')
    (hg : g.role = selectedNextRole root T f a M)

include hb hi hl ha hf facts hnil hk hn hg hsound in
set_option maxHeartbeats 1800000 in
theorem preserve
    (he : Realizes (retrospectiveRoleMap root T f a) e)
    (agree : ∀ c ∈ (TransitionForm.ofState N).allClocks, e c = inc c)
    (fresh : NewRight T f a e) :
    SoundFrame (O.successor_origins owned T hl hnil facts hk hn) g e := by
  classical
  let O' := O.successor_origins owned T hl hnil facts hk hn
  let j : STLTableau.Judgement.Position P := ⟨k.val+1,by omega⟩
  have ft : Realizes g.role e := by
    intro x s r hr
    rw [hg] at hr
    apply he
    exact (retrospectiveRoleMap_iff root T hi f a x s r).2
      ((selectedNextRole_iff root T hi f a M x s r).1 hr).2
  refine ⟨ft,?_,?_⟩
  · intro u hu ht hnact
    have hnone : ∀ c, ¬Fired T u c := by
      intro c hc
      obtain ⟨d,hd,_⟩ := after_fire (T:=T) hi hl facts hnil hk hn hu ht hc
      exact hnact d ⟨_,hd⟩
    obtain ⟨I,hI,_⟩ := nonsimple_interval hu
    have hbnd : 2 ≤ intervalResolution (.bounded I) := by rw [←hI];exact hu
    have htrue : PieceTrue σ P (boundedTemporal u.val.1 I u.val.2.2) ⟨k.val+1,ht.choose⟩ := by
      have hform : theta u = boundedTemporal u.val.1 I u.val.2.2 := by
        unfold theta; rw [hI];cases u.val.1 <;> rfl
      rw [←hform]; exact ht.choose_spec
    unfold occ
    rw [hg]
    change (SlotFrame.occupiedFamily (virtual root) (selectedNextRole root T f a M)
      u.val.1 u.val.2.1 u.val.2.2).card < intervalResolution u.val.2.1
    rw [hI]
    apply before_open O T root hb hi hl f a (family_of ha) hnil facts.1 hn _ I _ hk _ rfl hbnd htrue
    intro x hx c m h
    exact hnone c ⟨x,hx,m,by rw [hI]; exact h⟩
  · intro d s r hr hz hs
    have hp := ft d s r hr
    rw [Fits,if_neg hz] at hp
    rw [hg] at hr
    obtain ⟨hd,role⟩ := (selectedNextRole_iff root T hi f a M d s r).mp hr
    by_cases old : d ∈ (TransitionForm.ofState N).allClocks
    · obtain ⟨t,q,hq⟩ := (f.domain _).mp old
      obtain ⟨rfl,rfl⟩ := RetrospectiveRole.functional_of_eq hi role (.input _ _ _ hq) rfl
      obtain ⟨hs',hv⟩ := hsound.valid _ _ _ hq hz hs
      refine ⟨hs',?_⟩
      rw [agree d old,hv]
      exact iff_of_false (fun h => carried_inactive hb hi hl ha facts hnil hn hq hz hd h.1)
        (fun h => active_new (T:=T) hi hl facts hnil hk hn hs h.1 old)
    obtain ⟨regS,hsel⟩ := fresh d s r role hz old hs
    obtain ⟨_,x,hx,c,m,hc,_⟩ := fresh_event hb hi hl (family_of ha) role old hz
    have fire : Fired T s.1 c := ⟨_,List.mem_toFinset.mp (Finset.mem_filter.mp hx).1,_,hc⟩
    have ht := fired_lit hl facts fire
    refine ⟨regS,?_⟩
    rw [hsel,sel_alt regS]
    constructor
    · intro ph
      have hj : Lit σ P j s.1 := phase_next rfl ht ph
      obtain ⟨y,hy,hy'⟩ := after_fire (T:=T) hi hl facts hnil hk hn hs hj fire
      obtain ⟨t,q,hts,_,hq,hqn⟩ := live_role g hy
      rw [hg] at hq
      have ry := ((selectedNextRole_iff root T hi f a M _ _ _).1 hq).2
      have eq := fresh_unique hb hi hl (family_of ha) (inj_of ha) hf
        role ry old hy' hz hqn hts.symm
      exact ⟨⟨c,eq.symm ▸ hy⟩,fun h => (flip rfl ht hj).1 h ph⟩
    · rintro ⟨hact,hph⟩
      exact of_not_not (fun h => hph ((flip (j:=j) rfl ht (lit_of_active hact)).2 h))

end
end STLTableau.Section4.SharedSpare
