/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.ClockAllocation.AlternatingFrame

/-! The two private names of a regular slot are both eligible left endpoints.
With the first as left, prefer the other private name to the shared name.
With the second as left, prefer the shared name to the first private name.
The left name identifies the row, including when a merge retains that name. -/
namespace STLTableau.Section4.Orient
open Section3 Finiteness SharedSpare
noncomputable section
variable {Clock Var : Type*} [Infinite Clock] {root : Formula Var}

def left (s : RootSlot root) (i : Bool) : Clock := code root (s, i)
def first (s : RootSlot root) (i : Bool) : Clock := if i then D (other s) else D s
def second (s : RootSlot root) (i : Bool) : Clock := if i then L s else D (other s)

/-- Test only the input support here. Distinctness from other fresh
introductions is checked separately by the allocation certificate. -/
def pick (A : Set Clock) (s : RootSlot root) (i : Bool) : Clock := by
  classical
  exact if first s i ∈ A then second s i else first s i

def Right (A : Set Clock) (u : TemporalKind × TimeInterval × Formula Var) (c d : Clock)
    (root : Formula Var) : Prop :=
  ∃ (s : RootSlot root) (i : Bool), reg s ∧ s.1.val = u ∧
    c = left s i ∧ d = pick A s i ∧ d ∉ A

theorem deterministic {A : Set Clock} {u} {c d e : Clock}
    (hd : Right A u c d root) (he : Right A u c e root) : d = e := by
  obtain ⟨s, b, _, _, hc, rfl, _⟩ := hd
  obtain ⟨t, g, _, _, hc', rfl, _⟩ := he
  have eq : (s, b) = (t, g) := (code root (Clock := Clock)).injective (hc.symm.trans hc')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  rfl

/- All visible two-clock predicates are drawn from four ordered pairs
per regular index, even on vertices outside the selected witness. -/
def catalog (u : Sig root) : Finset (Clock × Clock) := by
  classical
  exact Finset.univ.image (fun p : Fin (res u) × Bool × Bool =>
    let s : RootSlot root := ⟨u, p.1.castSucc⟩
    (left s p.2.1, if p.2.2 then second s p.2.1 else first s p.2.1))

theorem catalog_bound (u : Sig root) :
    (catalog (Clock := Clock) u).card ≤ 4 * res u := by
  classical
  unfold catalog
  apply Finset.card_image_le.trans
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

variable [DecidableEq Clock]

/-- Enumerate both available orientations of a fresh opening in one slot.
The blocked set includes names already introduced on this branch. -/
def leftChoices {C : Type*} [DecidableEq C] (blocked : Finset C) (c d : C) : Finset C :=
  {c, d} \ blocked

theorem mem_leftChoices {s : RootSlot root} {W : Finset Clock} {x : Clock} :
    x ∈ leftChoices W (L s) (D s) ↔
      (∃ i : Bool, x = left s i) ∧ x ∉ W := by
  simp [leftChoices, Bool.exists_bool, left, L, D]

/-- An executable first-free choice after the two candidates have been read
from the table. Its result is empty exactly when both names are blocked. -/
def chooseRight {C : Type*} [DecidableEq C] (blocked : Finset C) (x y : C) : Option C :=
  if x ∈ blocked then (if y ∈ blocked then none else some y) else some x

omit [Infinite Clock] in
theorem chooseRight_spec (blocked : Finset Clock) (x y : Clock) :
    chooseRight blocked x y = none ↔ x ∈ blocked ∧ y ∈ blocked := by
  unfold chooseRight
  split_ifs <;> simp_all

/-- Select against the fixed input A, then reject a collision with the
branch prefix W. Such a collision never changes the priority order. -/
def freshRight {C : Type*} [DecidableEq C] (A W : Finset C) (x y : C) : Option C :=
  (chooseRight A x y).bind fun d => if d ∈ W then none else some d

omit [Infinite Clock] in
theorem freshRight_spec (A W : Finset Clock) (x y d : Clock) :
    freshRight A W x y = some d ↔ chooseRight A x y = some d ∧ d ∉ W := by
  unfold freshRight
  cases h : chooseRight A x y with
  | none => simp
  | some z =>
    by_cases hzd : z = d <;> simp [hzd]

theorem dispatch {A : Finset Clock} {u} {c d : Clock} (h : Right A u c d root)
    {s : RootSlot root} {i : Bool} (hc : c = left s i) :
    chooseRight A (first s i) (second s i) = some d := by
  classical
  obtain ⟨t, j, _, _, hc', rfl, hf⟩ := h
  have eq : (s, i) = (t, j) := (code root (Clock := Clock)).injective (hc.symm.trans hc')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  by_cases hb : first s i ∈ A
  · have hh : pick (A : Set Clock) s i = second s i := if_pos hb
    rw [hh] at hf ⊢
    change second s i ∉ A at hf
    rw [chooseRight, if_pos hb, if_neg hf]
  · have hh : pick (A : Set Clock) s i = first s i := if_neg hb
    rw [hh, chooseRight, if_neg hb]

/-- The executable choice implements exactly the right-endpoint relation
for a regular slot of the specified signature. -/
theorem dispatch_iff {A : Finset Clock} {s : RootSlot root} (hr : reg s)
    (i : Bool) (d : Clock) :
    chooseRight A (first s i) (second s i) = some d ↔
      Right A s.1.val (left s i) d root := by
  refine ⟨fun h => ⟨s, i, hr, rfl, rfl, ?_⟩, fun h => dispatch h rfl⟩
  classical
  unfold chooseRight at h
  by_cases hf : first s i ∈ A
  · rw [if_pos hf] at h
    split at h
    · contradiction
    · rename_i hs
      cases h
      exact ⟨(if_pos hf).symm, hs⟩
  · rw [if_neg hf] at h
    cases h
    exact ⟨(if_neg hf).symm, hf⟩

/- The two fresh opening choices really are different: an empty input
selects different private lefts and different first right endpoints. -/
omit [DecidableEq Clock] in
theorem opening_alternatives (s : RootSlot root) (hr : reg s) :
    left (Clock := Clock) s false ≠ left s true ∧
    pick (∅ : Set Clock) s false = D s ∧
    pick (∅ : Set Clock) s true = D (other s) ∧
    D (Clock := Clock) s ≠ D (other s) := by
  refine ⟨fun h => Bool.false_ne_true
    (congrArg Prod.snd ((code root (Clock := Clock)).injective h)),
    ?_, ?_, (diff hr hr).symm⟩ <;> simp [pick, first]

end
end STLTableau.Section4.Orient
