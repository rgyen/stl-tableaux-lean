/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Inventory.RootSlotPalette
import STLTableaux.Finiteness.Inventory.ClockSupport

/-! Each signature has r regular left names and r + 1 right names.
The final right name is shared by all regular slots. The private triples used for role
tracking do not contribute any names to the graph. -/
namespace STLTableau.Section4.SharedSpare
open Finiteness Section3
open scoped STL
local notation "StateForm" => Section3.StateForm
local notation "TransitionForm" => Section3.TransitionForm
noncomputable section
variable {Clock Var : Type*} {root : Formula Var}
abbrev Sig (root : Formula Var) := ↥(rootTemporalSignatures root)
def res (u : Sig root) := temporalOriginCap u.val.2.1

variable [Infinite Clock]
abbrev virtual (root : Formula Var) : RootSlot root → FiniteInventory.Triple Clock Var :=
  rootSlotTriples root

abbrev Name (root : Formula Var) := RootSlot root × Bool

def code (root : Formula Var) : Name root ↪ Clock := by
  classical
  let a := Fintype.equivFin (Name root)
  exact ⟨fun x => Infinite.natEmbedding Clock (a x).val,
    (Infinite.natEmbedding Clock).injective.comp (Fin.val_injective.comp a.injective)⟩

/-- The last slot can use the first right name, including at resolution one. -/
def other (s : RootSlot root) : RootSlot root :=
  ⟨s.1, if s.2.val < SharedSpare.res s.1 then Fin.last _ else 0⟩

def reg (s : RootSlot root) := s.2.val < res s.1

/-- Left roles always have regular indices. -/
def LeftOK (ρ : ClockRoles Clock (RootSlot root)) :=
  ∀ c s, ρ c = some (s,0) → reg s

/-- The final inventory row repeats the first row with the right partners
reversed. No name is substituted in an actual selected derivation. -/
def short (s : RootSlot root) : RootSlot root :=
  if res s.1 ≤ s.2.val then ⟨s.1,0⟩ else s

theorem fix_left {s : RootSlot root} (h : reg s) : short s = s :=
  if_neg (Nat.not_le.mpr h)

theorem safe_short (s : RootSlot root) : reg (short s) := by
  unfold short
  split
  · exact show 0 < res s.1 from interval_resolution_pos _
  · exact Nat.lt_of_not_ge ‹_›

def table (root : Formula Var) (s : RootSlot root) : FiniteInventory.Triple Clock Var :=
  ⟨code root (short s,false),code root (s,true),code root (other s,true),
   s.1.val.1,s.1.val.2.1,s.1.val.2.2⟩

def L (s : RootSlot root) : Clock := code root (s,false)
def D (s : RootSlot root) : Clock := code root (s,true)
def Pool (s : RootSlot root) (x : Clock) := x = D s ∨ x = D (other s)
def Fits (s : RootSlot root) (r : Fin 3) (x : Clock) : Prop :=
  if r = 0 then x = L s else Pool s x
def Realizes (ρ : ClockRoles Clock (RootSlot root)) (e : Equiv.Perm Clock) :=
  ∀ x s r, ρ x = some (s,r) → Fits s r (e x)

/-- Each left name has at most two right partners, also off the selected path. -/
def pairs (root : Formula Var) : Finset (Clock × Clock) := by
  classical
  exact Finset.univ.image (fun p : RootSlot root × Bool =>
    (L (short p.1), D (if p.2 then other p.1 else p.1)))

theorem pairs_card (root : Formula Var) :
    (pairs (Clock := Clock) root).card ≤ 4 * literalFormulaSize root * formulaResolution root := by
  classical
  unfold pairs
  apply Finset.card_image_le.trans
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_bool]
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
  obtain ⟨⟨s,tag⟩,_,he⟩ := Finset.mem_image.mp h
  rcases tag with a | ⟨r,x,y⟩
  · cases he
  cases r <;> cases he
  · exact Finset.mem_image.mpr ⟨(s,false),Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨(s,true),Finset.mem_univ _,rfl⟩

def nameInterval (p : Name root) : TimeInterval := p.1.1.val.2.1

theorem name_at (s : RootSlot root) (i : Fin 3) :
    ∃ x : Name root, FiniteInventory.clockAt (table (Clock := Clock) root s) i = code root x ∧
      (table (Clock := Clock) root s).interval = nameInterval x := by
  fin_cases i
  · exact ⟨(short s,false),rfl,by unfold short; split <;> rfl⟩
  · exact ⟨(s,true),rfl,rfl⟩
  · exact ⟨(other s,true),rfl,rfl⟩

theorem name_bound (root : Formula Var) :
    Fintype.card (Name root) ≤ 4 * literalFormulaSize root * formulaResolution root := by
  rw [Fintype.card_prod,Fintype.card_bool]
  have h := rootSlot_card_le_size_resolution root
  nlinarith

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
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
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
      186 * literalFormulaSize root * formulaResolution root + 7 := by
  have hl := FiniteInventory.locals_card_le (rootPlainFormulas root) (table (Clock := Clock) root)
  have hg := guards_card (Clock := Clock) root
  have hr := resets_card (Clock := Clock) root
  have hs := rootSlot_card_le_size_resolution root
  have hn := name_bound root
  have hm := root_inventory_card_le_literal_size root
  have hpos := Nat.mul_le_mul_left (literalFormulaSize root) (formula_resolution_pos root)
  rw [mul_one] at hpos
  rw [mul_assoc] at hn hs ⊢
  omega

def palette (root : Formula Var) : Finset Clock := FiniteInventory.clocks (table root)

/-- The unused left name does not occur anywhere in the inventory. -/
theorem absent (u : Sig root) :
    L (Clock := Clock) (root := root) ⟨u,Fin.last _⟩ ∉ palette root := by
  classical
  intro hx
  obtain ⟨⟨s,i⟩,_,h⟩ := Finset.mem_image.mp hx
  fin_cases i
  · have he : short s = ⟨u,Fin.last _⟩ :=
      congrArg Prod.fst ((code root (Clock := Clock)).injective h)
    have hs := safe_short s
    rw [he] at hs
    exact (Nat.lt_irrefl (res u)) hs
  · have he := (code root (Clock := Clock)).injective h
    exact (Ne.symm Bool.false_ne_true) (congrArg Prod.snd he)
  · have he := (code root (Clock := Clock)).injective h
    exact (Ne.symm Bool.false_ne_true) (congrArg Prod.snd he)

/-- The rectangular name space overcounts the palette by one per signature. -/
theorem palette_exact (root : Formula Var) :
    (palette (Clock := Clock) root).card + (rootTemporalSignatures root).card =
      Fintype.card (Name root) := by
  classical
  let missing : Sig root → Clock := fun u => L (root := root) ⟨u,Fin.last _⟩
  let extra := (rootTemporalSignatures root).attach.image missing
  have inj : Function.Injective missing := by
    intro u v h
    exact congrArg (fun p : Name root => p.1.1) ((code root (Clock := Clock)).injective h)
  have dis : Disjoint (palette root) extra := by
    apply Finset.disjoint_left.mpr
    intro x hx he
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp he
    exact absent u hx
  have eq : palette root ∪ extra = Finset.univ.image (code root) := by
    ext x
    rw [Finset.mem_union]
    constructor
    · rintro (hx|hx)
      · obtain ⟨⟨s,i⟩,_,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y,hy,_⟩ := name_at (Clock := Clock) s i
        exact Finset.mem_image.mpr ⟨y,Finset.mem_univ _,hy.symm⟩
      · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨(⟨u,Fin.last _⟩,false),Finset.mem_univ _,rfl⟩
    · intro hx
      obtain ⟨⟨s,b⟩,_,rfl⟩ := Finset.mem_image.mp hx
      cases b
      · by_cases hr : reg s
        · have h : code (Clock:=Clock) root (short s,false) ∈ palette root :=
            FiniteInventory.clockAt_mem (table root) s 0
          rw [fix_left hr] at h
          exact Or.inl h
        · rcases s with ⟨u,i⟩
          have hi : i = Fin.last _ := Fin.ext (by
            change ¬i.val < temporalOriginCap u.val.2.1 at hr
            rw [Fin.val_last]; omega)
          subst i
          exact Or.inr (Finset.mem_image.mpr ⟨u,Finset.mem_attach _ _,rfl⟩)
      · exact Or.inl (FiniteInventory.clockAt_mem (table root) s 1)
  have h := congrArg Finset.card eq
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ (code root).injective,
    Finset.card_univ] at h
  unfold extra at h
  rwa [Finset.card_image_of_injective _ inj,Finset.card_attach] at h

theorem exact_count (root : Formula Var) :
    (palette (Clock := Clock) root).card =
      ∑ u ∈ rootTemporalSignatures root, (2 * intervalResolution u.2.1 + 1) := by
  apply Nat.add_right_cancel (m := (rootTemporalSignatures root).card)
  rw [palette_exact, Fintype.card_prod, Fintype.card_bool, rootSlot_card,
    Nat.mul_comm, Finset.mul_sum]
  have ones : (rootTemporalSignatures root).card = ∑ _u ∈ rootTemporalSignatures root, (1 : ℕ) := by
    simp
  rw [ones,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  unfold temporalOriginCap
  omega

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
