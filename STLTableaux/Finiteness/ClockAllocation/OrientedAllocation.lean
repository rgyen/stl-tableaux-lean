/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.ClockAllocation.OrientedPolicy
import STLTableaux.Finiteness.ClockAllocation.StoredSlotBounds

/-! Orient the alternating allocation witness. A slot may change orientation
only while unoccupied. The induction fixes all input clocks, including
names mentioned only by guards. The orientation is proof data, never
an extra input to the choice at an upper predicate. -/
namespace STLTableau.Section4.Orient
open Section3 Finiteness SharedSpare ResetTrimming
open scoped STL
local notation "S" => Section3.StateForm
local notation "Fml" => Section3.TransitionForm
noncomputable section
variable {Clock Var : Type*} [Infinite Clock] {root : Formula Var}

abbrev Bits (root : Formula Var) := RootSlot root → Bool

def sw (b : Bits root) (p : Name root) : Name root := by
  classical
  exact (p.1, if reg p.1 ∧ b p.1 = true then !p.2 else p.2)

theorem sw_inv (b : Bits root) : Function.Involutive (sw b) := by
  rintro ⟨s, i⟩
  by_cases h : reg s ∧ b s = true <;> simp [sw, h]

def rot (b : Bits root) : Equiv.Perm Clock :=
  Classical.choose (Equiv.Perm.exists_extending_pair (code root (Clock := Clock))
    (fun p => code root (sw b p)) (code root).injective
    ((code root).injective.comp (sw_inv b).injective))

theorem act (b : Bits root) (p : Name root) :
    rot b (code root p : Clock) = code root (sw b p) :=
  Classical.choose_spec (Equiv.Perm.exists_extending_pair (code root (Clock := Clock))
    (fun q => code root (sw b q)) (code root).injective
    ((code root).injective.comp (sw_inv b).injective)) p

theorem star (b : Bits root) {s : RootSlot root} (h : reg s) :
    rot b (D (other s) : Clock) = D (other s) := by
  have hh : ¬reg (other s) := by
    unfold reg at h
    unfold other
    rw [if_pos h]
    exact Nat.lt_irrefl _
  unfold D
  rw [act]
  simp [sw, hh]

theorem lrot (b : Bits root) {s : RootSlot root} (h : reg s) :
    rot b (L s : Clock) = left s (b s) := by
  unfold L left
  rw [act]
  cases hb : b s <;> simp [sw, h, hb]

theorem partners (b : Bits root) {s : RootSlot root} (h : reg s) {x : Clock}
    (hx : Pool s x) :
    rot b x = first s (b s) ∨ rot b x = second s (b s) := by
  rcases hx with rfl|rfl
  · unfold D
    rw [act]
    cases hb : b s <;> simp [sw, h, hb, first, second, L, D]
  · rw [star b h]
    cases b s <;> simp [first, second]

abbrev support (N : S Clock Var) := N.guardClocks ∪ N.localClocks

variable [DecidableEq Clock]
omit [DecidableEq Clock] [Infinite Clock] in
theorem support_image (N : S Clock Var) (e : Equiv.Perm Clock) :
    support (trimState (N.rename e)) = e '' support N := by
  change (N.rename e).guardClocks ∪ (N.rename e).localClocks = _
  rw [guardClocks_rename, Section3.StateForm.localClocks_rename, Set.image_union]

omit [DecidableEq Clock] [Infinite Clock] in
theorem sub (N : S Clock Var) : support N ⊆ (Section3.TransitionForm.ofState N).allClocks := by
  rw [ofState_support]
  exact Set.subset_union_left

omit [DecidableEq Clock] [Infinite Clock] in
theorem complete_support (N : S Clock Var) :
    (Section3.TransitionForm.ofState (trimState N)).allClocks = support (trimState N) := by
  rw [ofState_support]
  change support N ∪ (LocalResetSupport.restrictResets N.resets N.localClocks).clocks = support N
  rw [LocalResetSupport.restrictResets_clocks]
  exact Set.union_eq_self_of_subset_right (fun _ hx => Or.inr hx.2)

variable {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    {N M : S Clock Var} {J H Er : MixedJ Clock Var} {W : Set Clock}
    {owned : OwnedPending J N.resets W} {F : Fml Clock Var}
    {O : InputOrigins σ P α k N} {T : SelectedTree O.eligible O.strictClocks owned H Er}
    {v inc e : Equiv.Perm Clock}
    {f : SlotFrame (virtual root) N v} {a : Sig root → RootSlot root}

def Regular (f : SlotFrame (virtual root) N v) :=
  ∀ x s r, f.role x = some (s, r) → reg s

def Frame (root : Formula Var) (O : InputOrigins σ P α k N) (z : Equiv.Perm Clock) :=
  ∃ (v inc : Equiv.Perm Clock) (f : SlotFrame (virtual root) N v) (b : Bits root),
    SoundFrame O f inc ∧ UnitCase.Vacant O f ∧ Regular f ∧ z = inc.trans (rot b)

def update (T : SelectedTree O.eligible O.strictClocks owned H Er)
    (f : SlotFrame (virtual root) N v) (a : Sig root → RootSlot root)
    (b : Bits root) (e : Equiv.Perm Clock) (s : RootSlot root) : Bool := by
  classical
  exact if s ∈ SlotFrame.occupied f.role then b s else
    decide (∃ x r, RetrospectiveRole root T f a x s r ∧ r ≠ 0 ∧
      x ∉ (Section3.TransitionForm.ofState N).allClocks ∧ e x = D (other s))

theorem sameInput {b : Bits root} (fit : Realizes f.role inc) (ok : Regular f)
    (he : ∀ x ∈ (Section3.TransitionForm.ofState N).allClocks, e x = inc x)
    (x : Clock) (hx : x ∈ (Section3.TransitionForm.ofState N).allClocks) :
    (e.trans (rot (update T f a b e))) x = (inc.trans (rot b)) x := by
  classical
  obtain ⟨s, r, h⟩ := (f.domain _).mp hx
  have ho := (Finset.mem_filter.mp (role_mem h)).1
  have ha : update T f a b e s = b s := by simp [update, ho]
  dsimp only [Equiv.trans_apply]
  rw [he x hx]
  have hf := fit _ _ _ h
  have hr := ok _ _ _ h
  unfold Fits at hf
  split at hf
  · rw [hf, lrot _ hr, lrot _ hr, ha]
  rcases hf with h1|h1
  · rw [h1]; unfold D; rw [act, act]; simp [sw, ha]
  · rw [h1, star _ hr, star _ hr]

omit [DecidableEq Clock] in
theorem rot_closed (b : Bits root) {x : Clock} (hx : x ∈ palette root) :
    rot b x ∈ palette root := by
  classical
  obtain ⟨⟨s, i⟩, _, he⟩ := Finset.mem_image.mp hx
  obtain ⟨p, hp, _⟩ := name_at (Clock := Clock) s i
  have h : x = code root p := he.symm.trans hp
  rw [h, act]
  by_cases hg : reg p.1 ∧ b p.1 = true
  · simp only [sw, if_pos hg]
    cases hi : (!p.2)
    · have hl := FiniteInventory.clockAt_mem (table (Clock := Clock) root) p.1 0
      change L (short p.1) ∈ palette root at hl
      rwa [fix_left hg.1] at hl
    · exact FiniteInventory.clockAt_mem (table root) p.1 1
  · simp only [sw, if_neg hg]
    rwa [h] at hx

def Choices {E : Set (Predicate Clock Var)} {U : Set Clock}
    (root : Formula Var) (t : SelectedTree E U owned H Er) (z : Equiv.Perm Clock) :=
  ∀ ev ∈ t.usedNameEvents, ∀ c m kind I φ, ev.source = .upper c m kind I φ →
    Right (support (trimState (N.rename z))) (kind, I, φ) (z c) (z ev.x) root

variable (hb : ∀ h ∈ T.rawLedger, h.source.formula ≼ root)
    (hi : SafeNormalization J (.ofState N)) (hl : ∀ l, l ∈ owned.locals ↔ l ∈ N.locals)
    (ha : ∀ u, (a u).1 = u) (hf : ∀ u, a u ∉ SlotFrame.occupied f.role)
    (ok : LeftOK (retrospectiveRoleMap root T f a))
    (fit : Realizes (retrospectiveRoleMap root T f a) e)

/-- Enforce the palette on every real introduction, even before trim. -/
def Allocated {E : Set (Predicate Clock Var)} {U : Set Clock} (root : Formula Var)
    (t : SelectedTree E U owned H Er) (z : Equiv.Perm Clock) :=
  (t.usedFreshClocks.map z).Nodup ∧
  (∀ x ∈ t.usedFreshClocks, z x ∈ palette root ∧ z x ∉ support (trimState (N.rename z))) ∧
  ∀ ev ∈ t.usedNameEvents, ∀ m kind I φ, ev.source = .plain (timedFormula kind I φ) →
    Predicate.upper ev.x m kind I φ ∈ ev.body.currentPredicates →
    ∃ (s : RootSlot root) (i : Bool), reg s ∧ s.1.val = (kind, I, φ) ∧ z ev.x = left s i

/-- Replay a certified introduction after any prefix of actual fresh events.
The right priority uses the fixed generator support A. The freshness check
also excludes earlier introductions, even those later removed by trimming. -/
theorem replay_event {E : Set (Predicate Clock Var)} {U : Set Clock}
    {t : SelectedTree E U owned H Er} {z : Equiv.Perm Clock}
    (alloc : Allocated root t z) (choices : Choices root t z)
    (A : Finset Clock) (ha : (A : Set Clock) = support (trimState (N.rename z)))
    (pre post : List (UsedNameEvent (Clock := Clock) (Var := Var)))
    (ev : UsedNameEvent (Clock := Clock) (Var := Var))
    (atEv : t.usedNameEvents = pre ++ ev :: post) :
    let blocked := A ∪ (pre.map (fun e => z e.x)).toFinset
    z ev.x ∉ blocked ∧
    (∀ m k I φ, ev.source = .plain (timedFormula k I φ) →
      Predicate.upper ev.x m k I φ ∈ ev.body.currentPredicates →
      ∃ s : RootSlot root, reg s ∧ s.1.val = (k, I, φ) ∧
        z ev.x ∈ leftChoices blocked (L s) (D s)) ∧
    (∀ c m k I φ, ev.source = .upper c m k I φ →
      ∃ (s : RootSlot root) (i : Bool), reg s ∧ s.1.val = (k, I, φ) ∧
        z c = left s i ∧
        freshRight A blocked (first s i) (second s i) = some (z ev.x)) := by
  intro blocked
  have mem : ev ∈ t.usedNameEvents := by simp [atEv]
  have used : ev.x ∈ t.usedFreshClocks := by
    rw [← t.usedNameEvents_names]
    exact List.mem_map.mpr ⟨ev, mem, rfl⟩
  have fresh : z ev.x ∉ blocked := by
    have nd := alloc.1
    rw [← t.usedNameEvents_names, atEv, List.map_append, List.map_append,
      List.map_map] at nd
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (alloc.2.1 _ used).2 (ha ▸ (show z ev.x ∈ (A : Set Clock) from h))
    · exact (List.nodup_append.mp nd).2.2 _ (List.mem_toFinset.mp h)
        (z ev.x) (by simp) rfl
  refine ⟨fresh, ?_, ?_⟩
  · intro m k I φ src body
    obtain ⟨s, i, hr, hu, hx⟩ := alloc.2.2 ev mem m k I φ src body
    exact ⟨s, hr, hu, mem_leftChoices.mpr ⟨⟨i, hx⟩, fresh⟩⟩
  · intro c m k I φ src
    have right := choices ev mem c m k I φ src
    rw [← ha] at right
    obtain ⟨s, i, hr, hu, hc, _⟩ := id right
    exact ⟨s, i, hr, hu, hc, (freshRight_spec ..).mpr ⟨dispatch right hc, fresh⟩⟩

include hb hi hl ha ok fit in
theorem allocated (b : Bits root) : Allocated root T (e.trans (rot b)) := by
  classical
  let z := e.trans (rot b)
  refine ⟨T.usedFreshClocks_nodup.map z.injective, ?_, ?_⟩
  · intro x hx
    obtain ⟨s, r, hr⟩ := T.retrospective_used_name_coverage O root hb hl f a (family_of ha) hx
    have tag := (retrospectiveRoleMap_iff root T hi f a _ _ _).mpr hr
    obtain ⟨i, hy⟩ := at_slot (fun h => ok _ _ (h ▸ tag)) (fit x s r tag)
    constructor
    · apply rot_closed b (x := e x)
      rw [hy]
      exact FiniteInventory.clockAt_mem (table root) s i
    · rw [support_image]
      rintro ⟨y, hy', eq⟩
      have hn := T.usedFreshClocks_outside x hx
      have hyx := z.injective eq
      subst y
      have hsup := sub N hy'
      rw [← input_clock_support_of_safe hi] at hsup
      rcases hsup with h|h
      · exact hn (owned.covers_input (Or.inl (Or.inl h)))
      · exact hn (owned.covers_input (Or.inr h))
  · intro ev he m kind I φ hs hp
    let u : Sig root :=
      ⟨(kind, I, φ), T.opening_signature_mem root hb (T.usedNameEvents_ledger he) _ _ _ hs⟩
    have hr : RetrospectiveRole root T f a ev.x (a u) 0 := .opening ev he m u hs hp
    have tag := (retrospectiveRoleMap_iff root T hi f a _ _ _).mpr hr
    have h := ok _ _ tag
    have eq : e ev.x = L (a u) := fit _ _ _ tag
    exact ⟨a u, b (a u), h, congrArg Subtype.val (ha u), (congrArg (rot b) eq).trans (lrot _ h)⟩

include hb hi hl ha hf ok fit in
theorem follows (b : Bits root) : Choices root T (e.trans (rot (update T f a b e))) := by
  classical
  intro ev hev c m kind I φ hs
  have led := T.usedNameEvents_ledger hev
  obtain ⟨s, hc, hu⟩ := T.ledger_clocked_left_coverage O root hb hl f a (family_of ha)
    ev.toRawLedgerEntry led c kind I φ (.inl ⟨m, hs⟩)
  have hlr := (retrospectiveRoleMap_iff root T hi f a _ _ _).2 hc.toRole
  have hr := ok _ _ hlr
  have cl : e c = L s := fit _ _ _ hlr
  have hx := T.used_event_outside_input hi hev
  have tag : RetrospectiveRole root T f a ev.x s (alternateRight f.role s) :=
    .upper ev hev c m kind I φ hs s hc
  have nz := alternateRight_ne_zero f.role s
  have hd := fit _ _ _ ((retrospectiveRoleMap_iff root T hi f a _ _ _).mpr tag)
  rw [Fits, if_neg nz] at hd
  let w := update T f a b e
  let z := e.trans (rot w)
  let A := support (trimState (N.rename z))
  have fresh : z ev.x ∉ A := by
    unfold A
    rw [support_image]
    rintro ⟨d, h, eq⟩
    exact hx (z.injective eq ▸ sub N h)
  refine ⟨s, w s, hr, hu, ?_, ?_, fresh⟩
  · exact (congrArg (rot w) cl).trans (lrot w hr)
  change z ev.x = pick A s (w s)
  have good : z ev.x = first s (w s) ∨ z ev.x = second s (w s) := partners w hr hd
  by_cases occ : s ∈ SlotFrame.occupied f.role
  · have old : ∃ y q, f.role y = some (s, q) ∧ q ≠ 0 ∧ y ∈ support N := by
      rcases T.clocked_ledger_left_origin _ led c kind I φ (.inl ⟨m, hs⟩) with h|hop
      · obtain ⟨p, hp, hp'⟩ := h
        have h := (hl _).mp hp
        rcases hp' with ⟨v, rfl⟩|⟨y, v, d, rfl⟩
        · exact False.elim (O.no_upper _ _ _ _ _ h)
        obtain ⟨t, q, hq, ht, hy, _⟩ := f.predicates _ h
        have eq : s = t := RetrospectiveLeft.functional_of_eq hi hc (.input _ _ ht) rfl
        subst t
        refine ⟨y, q, hy, by omega, Or.inr ⟨_, h, ?_⟩⟩
        simp [Local.freeClocks, Local.toJudgement, Section3.Judgement.freeClocks]
      obtain ⟨evt, hevt, _, hex⟩ :=
        T.opening_name_producer hop.choose_spec.1 _ _ _ _ _ hop.choose_spec.2.choose_spec.2
      cases hc with
      | input x t hin =>
        have he := T.used_event_outside_input hi hevt
        rw [hex] at he
        exact False.elim (he ((f.domain _).2 ⟨_, _, hin⟩))
      | opening ev' he' b' u _ _ => exact False.elim (hf u occ)
    obtain ⟨y, q, hy, hq, hmem⟩ := old
    have ho := fit _ _ _ (retrospectiveRoleMap_input root T hi f a hy)
    rw [Fits, if_neg hq] at ho
    have hyo : z y ∈ A := by unfold A; rw [support_image]; exact ⟨y, hmem, rfl⟩
    have hpair : z y = first s (w s) ∨ z y = second s (w s) := partners w hr ho
    unfold pick
    split
    · rename_i h
      exact good.resolve_left (fun hh => fresh (hh.symm ▸ h))
    · rename_i h
      have hs := hpair.resolve_left (fun g => h (g ▸ hyo))
      exact good.resolve_right (fun hh => fresh ((hh.trans hs.symm).symm ▸ hyo))
  · have hiff : w s = true ↔ e ev.x = D (other s) := by
      dsimp only [w, update]
      rw [if_neg occ, decide_eq_true_eq]
      constructor
      · rintro ⟨y, q, hq, hne, out, eq⟩
        have same := fresh_unique hb hi hl (family_of ha) (inj_of ha) hf tag hq hx out nz hne rfl
        exact (congrArg e same).trans eq
      · intro h
        exact ⟨_, _, tag, nz, hx, h⟩
    have pref : z ev.x = first s (w s) := by
      change rot w (e ev.x) = _
      cases ww : w s
      · have he := hd.resolve_right (fun h => by have := hiff.mpr h; simp [ww] at this)
        rw [he]; unfold D; rw [act]; simp [sw, hr, ww, first, D]
      · rw [hiff.mp ww, star _ hr]; rfl
    unfold pick
    rw [if_neg (show first s (w s) ∉ A by rwa [← pref])]
    exact pref

/- Every slot used by a real branch has a regular index, including right-only
   names at a guard. This keeps changes to unoccupied slots invisible. -/
include ok in
theorem regMap (hi : SafeNormalization J (.ofState N)) (hr : Regular f)
    (x s r) (h : retrospectiveRoleMap root T f a x = some (s, r)) : reg s := by
  have hr' := (retrospectiveRoleMap_iff root T hi f a x s r).mp h
  cases hr' with
  | input x s r h => exact hr _ _ _ h
  | opening => exact ok _ _ h
  | upper ev he c m kind I φ hs s l =>
    exact ok _ _ ((retrospectiveRoleMap_iff root T hi f a _ _ _).mpr l.toRole)

end
end STLTableau.Section4.Orient
