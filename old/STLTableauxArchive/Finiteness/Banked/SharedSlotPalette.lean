/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Inventory.RootSlotPalette
import STLTableaux.Finiteness.Inventory.ClockSupport

/-! Fixed physical names for the reduced tableau. The private triples are
logical roles only. Three consecutive slots share four right names.
A single bank already has a vacancy by the resolution bound. A short
last bank in a multi-bank family reserves one more name than slots. -/
namespace STLTableau.Section4.Banked
open Finiteness Section3
open scoped STL
local notation "StateForm" => Section3.StateForm
local notation "TransitionForm" => Section3.TransitionForm
noncomputable section
variable {Clock Var : Type*} {root : Formula Var}
abbrev Sig (root : Formula Var) := ↥(rootTemporalSignatures root)
def res (u : Sig root) := temporalOriginCap u.val.2.1

/-- At most three left slots share a bank. A short final bank is not padded.
With a single bank, the family bound already leaves one vacancy. -/
def rights (r : ℕ) := r + 1 + (if r < 3 then 0 else r / 3 + 1)
def bank (s : RootSlot root) := s.2.val / 3
def width (s : RootSlot root) := min 4 (rights (res s.1) - 4 * bank s)
theorem cost (r : ℕ) (h : 1 ≤ r) : r + 1 + rights r ≤ 4 * r := by
  unfold rights
  split <;> omega

theorem width_bounds (s : RootSlot root) :
    min (res s.1) (min 3 (res s.1 + 1 - 3 * bank s)) < width s ∧
    width s ≤ 4 ∧ 4 * bank s + width s ≤ rights (res s.1) := by
  have hs : s.2.val < res s.1 + 1 := s.2.isLt
  unfold width bank rights
  split <;> omega

abbrev Right (root : Formula Var) := Σ u : Sig root, Fin (rights (res u))
abbrev Name (root : Formula Var) := RootSlot root ⊕ Right root

theorem name_bound (root : Formula Var) :
    Fintype.card (Name root) ≤ 4 * literalFormulaSize root * formulaResolution root := by
  classical
  rw [Fintype.card_sum, rootSlot_card]
  change _ + Fintype.card (Σ u : Sig root, Fin (rights (res u))) ≤ _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  unfold res Sig
  rw [Finset.sum_coe_sort (rootTemporalSignatures root) (fun u => rights (temporalOriginCap u.2.1))]
  rw [← Finset.sum_add_distrib, mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_left 4 (root_origin_budget_le_size_resolution root))
  unfold rootOriginBudget
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ => cost _ (interval_resolution_pos _)

variable [Infinite Clock]
def code (root : Formula Var) : Name root ↪ Clock := by
  classical
  let a := Fintype.equivFin (Name root)
  exact ⟨fun x => Infinite.natEmbedding Clock (a x).val,
    (Infinite.natEmbedding Clock).injective.comp (Fin.val_injective.comp a.injective)⟩

def left (s : RootSlot root) : Clock := code root (.inl s)
def index (s : RootSlot root) (j : ℕ) : Fin (rights (res s.1)) :=
  ⟨4 * bank s + j % width s, by
    have h := width_bounds s
    have hm := Nat.mod_lt j (show 0 < width s by omega)
    omega⟩
def right (s : RootSlot root) (j : ℕ) : Clock := code root (.inr ⟨s.1, index s j⟩)

theorem left_inj {s t : RootSlot root} (h : left (Clock := Clock) s = left t) : s = t :=
  Sum.inl.inj ((code root).injective h)
theorem lr (s t : RootSlot root) (j : ℕ) : left (Clock := Clock) s ≠ right t j :=
  fun h => by cases (code root).injective h
theorem right_eq {s t : RootSlot root} {i j : ℕ}
    (h : right (Clock := Clock) s i = right t j) :
    s.1 = t.1 ∧ bank s = bank t ∧ i % width s = j % width t := by
  have he := Sum.inr.inj ((code root).injective h)
  have hn := congrArg (fun x : Right root => x.2.val) he
  change 4 * bank s + i % width s = 4 * bank t + j % width t at hn
  have h1 := width_bounds s
  have h2 := width_bounds t
  have h3 := Nat.mod_lt i (show 0 < width s by omega)
  have h4 := Nat.mod_lt j (show 0 < width t by omega)
  exact ⟨congrArg (fun x : Right root => x.1) he, by omega, by omega⟩

/-- A logical role number is never used as a physical name. -/
def Fits (s : RootSlot root) (r : Fin 3) (x : Clock) : Prop :=
  if r = 0 then x = left s else ∃ j < width s, x = right s j
def Realizes (ρ : ClockRoles Clock (RootSlot root)) (e : Equiv.Perm Clock) :=
  ∀ c s r, ρ c = some (s,r) → Fits s r (e c)
abbrev virtual (root : Formula Var) : RootSlot root → FiniteInventory.Triple Clock Var :=
  rootSlotTriples root

/-- Two inventory entries per left slot encode the four possible pairs.
These records overlap on purpose. They are not private reservations. -/
def table (root : Formula Var) (p : RootSlot root × Bool) :
    FiniteInventory.Triple Clock Var :=
  let s := p.1
  let j : ℕ := if p.2 then 2 else 0
  ⟨left s, right s j, right s (j+1), s.1.val.1, s.1.val.2.1, s.1.val.2.2⟩

theorem right_entry (s : RootSlot root) (j : ℕ) (h : j < width s) :
    ∃ (b : Bool) (i : Fin 3), (i = 1 ∨ i = 2) ∧ right (Clock := Clock) s j =
        FiniteInventory.clockAt (table root (s,b)) i := by
  have hj := h.trans_le (width_bounds s).2.1
  interval_cases j
  · exact ⟨false,1,Or.inl rfl,rfl⟩
  · exact ⟨false,2,Or.inr rfl,rfl⟩
  · exact ⟨true,1,Or.inl rfl,rfl⟩
  · exact ⟨true,2,Or.inr rfl,rfl⟩

theorem entry {s : RootSlot root} {r : Fin 3} {x : Clock} (h : Fits s r x) :
    ∃ (b : Bool) (i : Fin 3), x = FiniteInventory.clockAt (table root (s,b)) i := by
  unfold Fits at h
  split at h
  · exact ⟨false,0,h⟩
  · obtain ⟨j,hj,rfl⟩ := h
    obtain ⟨b,i,_,hi⟩ := right_entry (Clock := Clock) s j hj
    exact ⟨b,i,hi⟩

/-- The archived inventory of cf37273. -/
def palette (root : Formula Var) : Finset Clock := FiniteInventory.clocks (table root)

end
end STLTableau.Section4.Banked
