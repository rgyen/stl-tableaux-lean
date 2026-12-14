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
namespace STLTableau.Section4.SharedSpare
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

/-- A bound on the actual physical palette used by the graph. -/
def pairs (root : Formula Var) : Finset (Clock × Clock) := by
  classical
  exact Finset.univ.image (fun p : RootSlot root × Fin 4 => (left p.1,right p.1 p.2.val))

theorem pairs_card (root : Formula Var) :
    (pairs (Clock := Clock) root).card ≤ 8 * literalFormulaSize root * formulaResolution root := by
  classical
  unfold pairs
  apply Finset.card_image_le.trans
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
  have h := rootSlot_card_le_size_resolution root
  nlinarith

theorem pair_mem (root : Formula Var) (P : Finset (Formula Var)) (c d : Clock)
    (m n : Marker) (k : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (h : Local.predicate (.bounded c d m n k I φ) ∈ FiniteInventory.locals P (table root)) :
    (c,d) ∈ pairs root := by
  classical
  unfold FiniteInventory.locals at h
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨x,_,hx⟩ := Finset.mem_image.mp h
      cases x <;> cases hx
    · obtain ⟨x,_,hx⟩ := Finset.mem_image.mp h
      cases hx
  obtain ⟨⟨⟨s,b⟩,tag⟩,_,he⟩ := Finset.mem_image.mp h
  rcases tag with a | ⟨r,x,y⟩
  · cases he
  cases b <;> cases r <;> cases he
  · exact Finset.mem_image.mpr ⟨(s,0),Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨(s,1),Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨(s,2),Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨(s,3),Finset.mem_univ _,rfl⟩

/-- Counting by physical name avoids overcounting the guards and resets
of right clocks shared between different records in the inventory. -/
def nameInterval : Name root → TimeInterval
  | .inl s => s.1.val.2.1
  | .inr x => x.1.val.2.1

theorem name_at (s : RootSlot root × Bool) (i : Fin 3) :
    ∃ x : Name root, FiniteInventory.clockAt (table (Clock := Clock) root s) i = code root x ∧
      (table (Clock := Clock) root s).interval = nameInterval x := by
  let j : ℕ := if s.2 then 2 else 0
  fin_cases i
  · exact ⟨.inl s.1,rfl,rfl⟩
  · exact ⟨.inr ⟨s.1.1,index s.1 j⟩,rfl,rfl⟩
  · exact ⟨.inr ⟨s.1.1,index s.1 (j+1)⟩,rfl,rfl⟩

theorem guards_card (root : Formula Var) :
    (FiniteInventory.guards (table (Clock := Clock) root)).card ≤
      15 * Fintype.card (Name root) := by
  classical
  let g := fun x : Name root × Fin 5 × Fin 3 =>
    (⟨code root x.1,FiniteInventory.relationAt x.2.1,
      FiniteInventory.endpoint (nameInterval x.1) x.2.2⟩ : Guard Clock)
  have sub : FiniteInventory.guards (table root) ⊆ Finset.univ.image g := by
    intro a ha
    obtain ⟨⟨s,i,k,j⟩,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x,hx,hi⟩ := name_at (Clock := Clock) s i
    refine Finset.mem_image.mpr ⟨(x,k,j),Finset.mem_univ _,?_⟩
    dsimp only [g]
    rw [hx,hi]
  apply (Finset.card_le_card sub).trans
  apply Finset.card_image_le.trans
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  omega

theorem resets_card (root : Formula Var) :
    (FiniteInventory.resets (table (Clock := Clock) root)).card ≤ 3 * Fintype.card (Name root) := by
  classical
  let g := fun x : Name root × Fin 3 =>
    (code (Clock := Clock) root x.1, FiniteInventory.endpoint (nameInterval x.1) x.2)
  have sub : FiniteInventory.resets (table root) ⊆ Finset.univ.image g := by
    intro a ha
    obtain ⟨⟨s,i,j⟩,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x,hx,hi⟩ := name_at (Clock := Clock) s i
    refine Finset.mem_image.mpr ⟨(x,j),Finset.mem_univ _,?_⟩
    dsimp only [g]
    rw [hx,hi]
  apply (Finset.card_le_card sub).trans
  apply Finset.card_image_le.trans
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
  omega

theorem exponent (root : Formula Var) :
    2 * ((FiniteInventory.locals (rootPlainFormulas root) (table (Clock := Clock) root)).card +
      (FiniteInventory.guards (table (Clock := Clock) root)).card +
      (FiniteInventory.resets (table (Clock := Clock) root)).card) + 1 ≤
      226 * literalFormulaSize root * formulaResolution root + 7 := by
  have hl := FiniteInventory.locals_card_le (rootPlainFormulas root) (table (Clock := Clock) root)
  rw [Fintype.card_prod,Fintype.card_bool] at hl
  have hg := guards_card (Clock := Clock) root
  have hr := resets_card (Clock := Clock) root
  have hs := rootSlot_card_le_size_resolution root
  have hn := name_bound root
  have hm := root_inventory_card_le_literal_size root
  have hpos := Nat.mul_le_mul_left (literalFormulaSize root) (formula_resolution_pos root)
  rw [mul_one] at hpos
  rw [mul_assoc] at hn hs ⊢
  omega

/-- An inventory built from physical pairs, not the virtual triples. -/
def palette (root : Formula Var) : Finset Clock := FiniteInventory.clocks (table root)

/-- Every physical name really occurs in the inventory, including those
in a final bank of size two or three. -/
theorem palette_exact (root : Formula Var) :
    (palette (Clock := Clock) root).card = Fintype.card (Name root) := by
  classical
  have eq : palette (Clock := Clock) root = Finset.univ.image (code root) := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨s,i⟩,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y,hy,_⟩ := name_at (Clock := Clock) s i
      exact Finset.mem_image.mpr ⟨y,Finset.mem_univ _,hy.symm⟩
    · intro hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
      rcases y with s | ⟨u,n⟩
      · exact FiniteInventory.clockAt_mem (table root) (s,false) 0
      have hn := n.isLt
      have hs : 3 * (n.val / 4) < res u + 1 := by
        unfold rights at hn
        split at hn <;> omega
      let s : RootSlot root := ⟨u,⟨3 * (n.val / 4),hs⟩⟩
      have hb : bank s = n.val / 4 := by
        change 3 * (n.val / 4) / 3 = _
        omega
      have hw : n.val % 4 < width s := by
        unfold width
        rw [hb]
        change n.val % 4 < min 4 (rights (res u) - 4 * (n.val / 4))
        omega
      have he : index s (n.val % 4) = n := by
        apply Fin.ext
        change 4 * bank s + (n.val % 4) % width s = n.val
        rw [Nat.mod_eq_of_lt hw,hb]
        omega
      obtain ⟨b,i,_,hi⟩ := right_entry (Clock := Clock) s _ hw
      have h := FiniteInventory.clockAt_mem (table (Clock := Clock) root) (s,b) i
      rw [← hi,right,he] at h
      exact h
  rw [eq,Finset.card_image_of_injective _ (code root).injective,Finset.card_univ]

/-- The bound on pairing is for all graph vertices and all three labels,
not just vertices chosen by the completeness construction. -/
def Paired (root : Formula Var) (S : StateForm Clock Var) : Prop :=
  ∀ c d m n k I φ, Local.predicate (.bounded c d m n k I φ) ∈ S.locals →
    (c,d) ∈ pairs root

theorem paired_of_within (root : Formula Var) {S : StateForm Clock Var}
    (hs : FiniteInventory.Within (FiniteInventory.locals (rootPlainFormulas root) (table root))
      (FiniteInventory.guards (table root)) (FiniteInventory.resets (table root)) S) :
    Paired root S :=
  fun c d m n k I φ h => pair_mem root _ c d m n k I φ (hs.1 h)

end
end STLTableau.Section4.SharedSpare
