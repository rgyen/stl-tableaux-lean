/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.ClockAllocation.StoredSlotBounds
import STLTableaux.Tableau.Construction.TableauState

/-! One physical left and one physical right per regular slot. Layouts are chosen
once for each generator, independently of the signal and the path. The old
shared rights remain available as symbolic names in the finite control. -/
namespace STLTableau.Section4.Compact
open Finiteness Section3 ResetTrimming SharedSpare
open scoped STL
local notation "S" => Section3.StateForm
local notation "TF" => Section3.TransitionForm
noncomputable section
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]
variable {root : Formula Var} {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    {N M : S Clock Var} {J H Er : MixedJ Clock Var} {W : Set Clock}
    {owned : OwnedPending J N.resets W} {F : TF Clock Var}
    {O : InputOrigins σ P α k N} {T : SelectedTree O.eligible O.strictClocks owned H Er}
    {inc : Equiv.Perm Clock}
/-- Remove exactly the last right name of each temporal signature. -/
def pool (root : Formula Var) : Finset Clock :=
  palette root \ ((rootTemporalSignatures root).attach.image
    (fun u => D (root := root) ⟨u,Fin.last _⟩))

theorem pool_card (root : Formula Var) :
    (pool (Clock := Clock) root).card =
      ∑ u ∈ rootTemporalSignatures root, 2 * intervalResolution u.2.1 := by
  classical
  let d : Sig root → Clock := fun u => D (root := root) ⟨u,Fin.last _⟩
  have sub : (rootTemporalSignatures root).attach.image d ⊆ palette root := by
    intro x h
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
    exact FiniteInventory.clockAt_mem (table root) ⟨u,Fin.last _⟩ 1
  have inj : Function.Injective d := fun _ _ h => congrArg Sigma.fst (dinj h)
  unfold pool
  rw [Finset.card_sdiff_of_subset sub,Finset.card_image_of_injective _ inj,Finset.card_attach,
    exact_count,Finset.sum_add_distrib]
  simp

theorem regular_mem {s : RootSlot root} (hr : reg s) (b : Bool) :
    code (Clock := Clock) root (s,b) ∈ pool root := by
  refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
  · cases b
    · have h : code (Clock := Clock) root (short s,false) ∈ palette root :=
        FiniteInventory.clockAt_mem (table root) s 0
      rwa [fix_left hr] at h
    exact FiniteInventory.clockAt_mem (table root) s 1
  intro h
  obtain ⟨u,_,he⟩ := Finset.mem_image.mp h
  have eq : (⟨u,Fin.last _⟩ : RootSlot root) = s :=
    congrArg Prod.fst ((code root (Clock := Clock)).injective he)
  subst s
  exact Nat.lt_irrefl _ hr

/-- Regular names are fixed. At resolution one either right goes to slot zero.
At higher resolution a shared right stays in the same signature and on the right. -/
def Spec (root : Formula Var) (N : S Clock Var) (e : Equiv.Perm Clock) : Prop :=
  ∀ x ∈ N.freeClocks, e x ∈ pool root ∧
    (∀ s : RootSlot root, x = L s → e x = x) ∧
    ∀ s : RootSlot root, x = D s → e x = D (short s) ∨
      (2 ≤ res s.1 ∧ ¬reg s ∧ ∃ t : RootSlot root, t.1 = s.1 ∧ reg t ∧ e x = D t)

def layout (root : Formula Var) (N : S Clock Var) : Equiv.Perm Clock := by
  classical
  exact if h : ∃ e, Spec root N e then h.choose else Equiv.refl _

/-- Pack a selected generator by its witnessed roles. Only the restriction of
the permutation to free clocks is implemented by the physical tableau. -/
theorem ready (hp : PackedAt root O inc) :
    Spec root (trimState (N.rename inc)) (layout root (trimState (N.rename inc))) := by
  classical
  suffices ∃ e, Spec root (trimState (N.rename inc)) e by
    unfold layout; rw [dif_pos this]; exact this.choose_spec
  obtain ⟨v,f,hs,_,hl⟩ := hp
  let A := (Section3.TransitionForm.ofState N).allClocks
  letI := (Section3.TransitionForm.ofState N).allClocks_finite.fintype
  have hp (c : A) : ∃ a : RootSlot root × Fin 3, f.role c.val = some a := by
    obtain ⟨s,r,h⟩ := (f.domain c).mp c.property
    exact ⟨(s,r),h⟩
  choose pos hpos using hp
  let idx (c : A) := (short (pos c).1, decide ((pos c).2 ≠ 0))
  have inj : Function.Injective idx := by
    intro x y h
    obtain ⟨he,hb⟩ := Prod.mk.inj h
    have hh : (pos x).2 ≠ 0 ↔ (pos y).2 ≠ 0 := by apply not_congr; simpa using hb
    by_cases hx : (pos x).2 = 0
    · have hy : (pos y).2 = 0 := by tauto
      have aux (z : A) (hz : (pos z).2 = 0) : reg (pos z).1 :=
        hl _ _ ((hpos z).trans (by rw [← hz]))
      rw [fix_left (aux x hx),fix_left (aux y hy)] at he
      exact Subtype.ext (f.injective x y _ _ (hpos x)
        ((hpos y).trans (congrArg some (Prod.ext he.symm (hy.trans hx.symm)))))
    have hy := hh.mp hx
    have fam := congrArg Sigma.fst he
    have sh (s : RootSlot root) : (short s).1 = s.1 := by unfold short; split <;> rfl
    rw [sh,sh] at fam
    have eq : (pos x).1 = (pos y).1 := by
      by_cases hbig : 2 ≤ res (pos x).1.1
      · rwa [fix_left (hs.valid _ _ _ (hpos x) hx hbig).1,
          fix_left (hs.valid _ _ _ (hpos y) hy (fam ▸ hbig)).1] at he
      have card : (occ f (pos x).1.1).card ≤ 1 :=
        (f.occupied_bound _ _ _).trans (show res (pos x).1.1 ≤ 1 by omega)
      exact Finset.card_le_one.mp card _ (role_mem (hpos x)) _ (fam.symm ▸ role_mem (hpos y))
    exact Subtype.ext (right_one (q:=(pos y).2) (hpos x) ((hpos y).trans
      (congrArg some (Prod.ext eq.symm rfl))) hx hy)
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair (fun x : A => inc x)
    (fun x => code (Clock := Clock) root (idx x)) (inc.injective.comp Subtype.val_injective)
      ((code root).injective.comp inj)
  refine ⟨e,?_⟩
  rw [Spec,trimState_freeClocks,Section3.StateForm.freeClocks_rename]
  rintro _ ⟨c,hc,rfl⟩
  have hca : c ∈ A := by
    unfold A; rw [ofState_support]; rcases hc with h|h
    · exact .inl (.inl h)
    exact .inl (.inr h.1)
  let x : A := ⟨c,hca⟩
  rw [show e (inc c) = _ from he x]
  refine ⟨regular_mem (safe_short _) _,?_⟩
  have h := hs.fit _ _ _ (hpos x)
  change Fits _ _ (inc c) at h
  unfold Fits at h; unfold idx
  by_cases hz : (pos x).2 = 0
  · rw [if_pos hz] at h
    have hr := hl _ _ ((hpos x).trans (by rw [← hz]))
    rw [h,fix_left hr]
    simp only [hz,ne_eq,not_true_eq_false,decide_false]
    exact ⟨fun _ _ => rfl,fun s h => (sep (.inl rfl : Pool s (D s)) h).elim⟩
  rw [if_neg hz] at h
  rw [decide_eq_true hz]
  refine ⟨fun s h' => (sep h h'.symm).elim,?_⟩
  intro s heq
  rcases h with h|h
  · rw [dinj (heq.symm.trans h)]; exact .inl rfl
  rw [dinj (heq.symm.trans h)]
  by_cases big : 2 ≤ res (pos x).1.1
  · have regx := (hs.valid _ _ _ (hpos x) hz big).1
    refine .inr ⟨big, ?_, (pos x).1, rfl, regx, ?_⟩
    · simp only [reg, other, if_pos (show (pos x).1.2.val < res (pos x).1.1 from regx),
        Fin.val_last]
      exact Nat.lt_irrefl _
    rw [fix_left regx]
    rfl
  left
  suffices ∀ s : RootSlot root, ¬ 2 ≤ res s.1 → short s = ⟨s.1,0⟩ by
    rw [this _ big,this _ (show ¬2 ≤ res (other (pos x).1).1 from big)];rfl
  rintro ⟨u,i⟩ h
  unfold short; split
  · rfl
  · congr 1; exact Fin.ext (show i.val = 0 by change ¬ 2 ≤ res u at h; simp only at *; omega)

/-- A state-local test. No witness valuations or future truth values occur here. -/
def Good (root : Formula Var) (s : ClosureState Clock Var) : Prop :=
  Spec root s.generator (layout root s.generator) ∧
  ∀ M, s.form.nextPart = some M →
    Spec root M (layout root M) ∧
    ∀ x ∈ s.generator.freeClocks, x ∈ M.freeClocks →
      layout root s.generator x = layout root M x

/-- A shared right at resolution at least two would be active on input.
The selected tree cannot carry it to the next input (carried_inactive). -/
theorem compatible (hp : PackedAt root O inc) (e : Equiv.Perm Clock)
    (he : ∀ x ∈ (Section3.TransitionForm.ofState N).allClocks, e x = inc x)
    (hb : ∀ a ∈ T.rawLedger, a.source.formula ≼ root)
    (hi : SafeNormalization J (.ofState N)) (hl : ∀ l, l ∈ owned.locals ↔ l ∈ N.locals)
    (hnil : owned.nextInputs = [])
    (facts : SelectedOutputFacts owned ∅ O.strictClocks σ P α k H Er F)
    (hn : F.nextPart = some M)
    (hs : Spec root (trimState (M.rename e)) (layout root (trimState (M.rename e))))
    (x : Clock) (hx : x ∈ (trimState (N.rename inc)).freeClocks)
    (hy : x ∈ (trimState (M.rename e)).freeClocks) :
    layout root (trimState (N.rename inc)) x = layout root (trimState (M.rename e)) x := by
  have l := ready hp x hx
  have r := hs x hy
  rw [trimState_freeClocks,Section3.StateForm.freeClocks_rename] at hx hy
  obtain ⟨c,hc,rfl⟩ := hx
  have sub (Y : S Clock Var) : Y.freeClocks ⊆ (Section3.TransitionForm.ofState Y).allClocks := by
    rw [ofState_support]; rintro _ (h|h)
    · exact .inl (.inl h)
    exact .inl (.inr h.1)
  rw [←he c (sub N hc)] at hy
  obtain ⟨d,hd,eq⟩ := hy
  have hdc := e.injective eq
  subst d
  obtain ⟨v,f,hf,_,_⟩ := hp
  obtain ⟨s,i,h⟩ := (f.domain _).mp (sub N hc)
  have ht := hf.fit _ _ _ h
  unfold Fits at ht
  split at ht
  · exact (l.2.1 _ ht).trans (r.2.1 _ ht).symm
  rename_i hz
  suffices ∀ t : RootSlot root, inc c = D t → ¬(2 ≤ res t.1 ∧ ¬reg t) by
    obtain ⟨t,ht⟩ : ∃ t, inc c = D (root := root) t := ht.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
    exact ((l.2.2 t ht).resolve_right (fun h => this t ht ⟨h.1,h.2.1⟩)).trans
      ((r.2.2 t ht).resolve_right (fun h => this t ht ⟨h.1,h.2.1⟩)).symm
  rintro t heq ⟨hbig,hnot⟩
  have hsig : s.1 = t.1 := sig_eq ht (Or.inl heq : Pool t (inc c))
  rw [← hsig] at hbig
  obtain ⟨hr,hact⟩ := hf.valid _ _ _ h hz hbig
  rcases ht with h1|h2
  · exact hnot (dinj (heq.symm.trans h1) ▸ hr)
  obtain ⟨a,ha,_⟩ := choose_slots f
  exact carried_inactive hb hi hl ha facts hnil hn h hz (sub M hd) ((hact.mp h2).1)
end
end STLTableau.Section4.Compact
