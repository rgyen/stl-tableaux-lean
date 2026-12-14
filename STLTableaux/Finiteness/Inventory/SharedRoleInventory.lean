/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Inventory.SharedSlotPalette
import STLTableaux.Finiteness.Inventory.RoleTypedInventory

/-! Place the actual generator and completed form in the reduced clock inventory. -/
namespace STLTableau.Section4.SharedSpare
open Finiteness Section3
open scoped STL
local notation "StateForm" => Section3.StateForm
local notation "TransitionForm" => Section3.TransitionForm
noncomputable section
variable {Clock Var : Type*}
variable {root : Formula Var} [Infinite Clock]

theorem at_slot {s : RootSlot root} {r : Fin 3} {x : Clock} (ok : r = 0 → reg s) (h : Fits s r x) :
    ∃ i, x = FiniteInventory.clockAt (table root s) i := by
  unfold Fits at h
  split at h
  · rename_i hz
    exact ⟨0,show x = L (short s) by rw [fix_left (ok hz)];exact h⟩
  rcases h with h|h
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
private theorem mark_surjective (m : Marker) : ∃b,FiniteInventory.mark b=m := by
  cases m
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩

private theorem relation_surjective (r : ClockRelation) :
    ∃ i : Fin 5, FiniteInventory.relationAt i = r := by
  cases r with
  | ge => exact ⟨0,rfl⟩
  | gt => exact ⟨1,rfl⟩
  | eq => exact ⟨2,rfl⟩
  | lt => exact ⟨3,rfl⟩
  | le => exact ⟨4,rfl⟩

theorem predicate_mem (P : Finset (Formula Var)) {ρ : ClockRoles Clock (RootSlot root)}
    (e : Equiv.Perm Clock) (he : Realizes ρ e) (ok : LeftOK ρ) (p : Predicate Clock Var)
    (hp : SlotFrame.PredicateTyped (virtual root) ρ p)
    (hplain : ∀ φ, p = .plain φ → φ ∈ P) :
    Local.predicate (p.rename e) ∈ FiniteInventory.locals P (table root) := by
  classical
  unfold FiniteInventory.locals
  simp only [Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
  cases p with
  | plain φ => exact Or.inl (Or.inr ⟨φ,hplain φ rfl,rfl⟩)
  | upper c m kind I φ =>
    obtain ⟨s,hc,hk,hI,hφ⟩ := hp
    obtain ⟨b,hb⟩ := mark_surjective m
    have hl : e c = L (short s) := by rw [fix_left (ok c s hc)];exact he c s 0 hc
    refine Or.inr ⟨(s,Sum.inl b),?_⟩
    rw [hk,hI,hφ]
    simp only [FiniteInventory.slotLocal,Predicate.rename,hb,hl]
    rfl
  | bounded c d m q kind I φ =>
    obtain ⟨s,r,hr,hc,hd,hk,hI,hφ⟩ := hp
    obtain ⟨bm,hm⟩ := mark_surjective m
    obtain ⟨bq,hq⟩ := mark_surjective q
    have hl : e c = L (short s) := by rw [fix_left (ok c s hc)];exact he c s 0 hc
    have ht := he d s r hd
    rw [Fits,if_neg (show r ≠ 0 by omega)] at ht
    rw [hk,hI,hφ]
    rcases ht with h | h
    · refine Or.inr ⟨(s,Sum.inr (false,bm,bq)),?_⟩
      simp only [Predicate.rename,hl,h,FiniteInventory.slotLocal,hm,hq]
      rfl
    · refine Or.inr ⟨(s,Sum.inr (true,bm,bq)),?_⟩
      simp only [Predicate.rename,hl,h]
      simp only [FiniteInventory.slotLocal,hm,hq]
      rfl

/-- Full StateForm inventory membership, including guards and reset values. -/
theorem state_within
    {role : ClockRoles Clock (RootSlot root)}
    {S : Section3.StateForm Clock Var} (typed : SlotFrame.StateTyped (virtual root) role S)
    (P : Finset (Formula Var)) (e : Equiv.Perm Clock)
    (he : Realizes role e) (ok : LeftOK role)
    (hplain : ∀ φ, Local.predicate (.plain φ) ∈ S.locals → φ ∈ P) :
    FiniteInventory.Within (FiniteInventory.locals P (table root))
      (FiniteInventory.guards (table root)) (FiniteInventory.resets (table root))
      (S.rename e) := by
  classical
  constructor
  · rintro l ⟨a,ha,rfl⟩
    cases a with
    | terminal =>
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_image.2 ⟨none,Finset.mem_univ _,rfl⟩
    | marker m =>
        obtain ⟨b,hb⟩ := mark_surjective m
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_image.2 ⟨some b,Finset.mem_univ _,by simp only [hb,Local.rename]⟩
    | predicate p =>
        apply predicate_mem P e he ok p (typed.predicates p ha)
        intro φ hp
        subst p
        exact hplain φ ha
  · constructor
    · rintro g ⟨a,ha,rfl⟩
      obtain ⟨s,r,j,hr,hj⟩ := typed.guards a ha
      obtain ⟨i,hi⟩ := relation_surjective a.relation
      apply Finset.mem_image.2
      obtain ⟨z,hz⟩ := at_slot (fun hz => ok _ _ (by rw [hz] at hr;exact hr)) (he _ _ _ hr)
      refine ⟨(s,z,i,j),Finset.mem_univ _,?_⟩
      cases a
      dsimp only at hr hj hi hz
      simp only [Guard.rename,hz,hi,hj]
      rfl
    · intro c a hc
      change S.resets.value (e.symm c)=some a at hc
      obtain ⟨s,r,j,hr,hj⟩ := typed.resets (e.symm c) a hc
      obtain ⟨z,hh⟩ := at_slot (fun hz => ok _ _ (by rw [hz] at hr;exact hr)) (he (e.symm c) s r hr)
      simp only [Equiv.apply_symm_apply] at hh
      apply Finset.mem_image.2
      exact ⟨(s,z,j),Finset.mem_univ _,by rw [←hh,hj]; rfl⟩

/-- Both actual current and next components are included, with no semantic
predicate replacing literal inventory membership. -/
theorem transition_within
    {role : ClockRoles Clock (RootSlot root)}
    {F : Section3.TransitionForm Clock Var}
    (typed : SlotFrame.TransitionTyped (virtual root) role F)
    (P : Finset (Formula Var)) (e : Equiv.Perm Clock)
    (he : Realizes role e) (ok : LeftOK role)
    (hplain : ∀ φ, Local.predicate (.plain φ) ∈ F.current.locals → φ ∈ P)
    (hplainNext : ∀ N, F.nextPart = some N →
       ∀ φ, Local.predicate (.plain φ) ∈ N.locals → φ ∈ P) :
    FiniteInventory.TransitionWithin (FiniteInventory.locals P (table root))
      (FiniteInventory.guards (table root)) (FiniteInventory.resets (table root))
      (renameTransition e F) := by
  refine ⟨state_within typed.current P e he ok hplain,?_⟩
  intro N hn
  cases hnext : F.nextPart with
  | none => simp [renameTransition,hnext] at hn
  | some M =>
      have hN : N=M.rename e := by simpa [renameTransition,hnext] using hn.symm
      subst N
      exact state_within (typed.next M hnext) P e he ok (hplainNext M hnext)

end
end STLTableau.Section4.SharedSpare
