/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Correctness.RawFiniteTableau

/-! The compiled tableau, edge support and valuation transport. -/
namespace STLTableau.Section4.Compact
open Section3 Finiteness RawFiniteness LocalResetSupport
noncomputable section
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]
local notation "V" => ClosureState Clock Var
local notation "S" => Section3.StateForm Clock Var
variable (X : Set Var) (root : Formula Var)
local notation "Old" => finiteTableau (Clock := Clock) X root

/-- Only the next generator's free clocks can read a reset. Use the layout
which the next state will use when it reads those values. -/
def outReset (s : V) : ClockResetSet Clock :=
  match s.form.nextPart with
  | none => .empty
  | some N => (restrictResets s.form.current.resets N.freeClocks).rename (layout root N)

/-- Guards are evaluated before the reset, in the current generator layout. -/
def enter (s : V) : EdgeLabel Clock :=
  ⟨Guard.rename (layout root s.generator) '' s.form.current.guards,
    s.form.current.guards_finite.image _,outReset root s⟩

def safe (s : V) := s ∈ (Old).states ∧ Good root s

/-- The old state pairs are finite control data, not physical register files.
Link a next input to its literal generator. Retain both acceptance conditions. -/
def graph : Tableau Clock Var (V) where
  realVariables := X
  clocks := (pool root : Finset Clock)
  states := {s | safe X root s}
  initial := {a | safe X root a.2 ∧ a.2.generator = plainInitialState root ∧ a.1 = enter root a.2}
  edges := {a | safe X root a.1 ∧ safe X root a.2.2 ∧
    a.1.form.nextPart = some a.2.2.generator ∧ a.2.1 = enter root a.2.2}
  final := {s | s.form.nextPart = none ∧ safe X root s}
  label := Generated.labels
  label_atomic := fun _ _ h => h.2
local notation "New" => graph (Clock := Clock) X root
variable {X root} {s : ClosureState Clock Var} {N : Section3.StateForm Clock Var}
theorem frees (hs : safe X root s) : s.form.freeClocks ⊆ s.generator.freeClocks :=
  RawCompletedDerivation.Admitted.free_subset hs.1.1.2

theorem support (hs : safe X root s) :
    (∀ g ∈ (enter root s).guards, g.clock ∈ pool root) ∧
      (enter root s).resets.clocks ⊆ ((pool root : Finset Clock) : Set Clock) := by
  constructor
  · rintro _ ⟨g,hg,rfl⟩
    exact (hs.2.1 _ (frees hs (.inl ⟨g,hg,rfl⟩))).1
  change (outReset root s).clocks ⊆ _
  unfold outReset
  split
  · rw [empty_reset_clocks];exact Set.empty_subset _
  · rename_i M hm
    rw [ClockResetSet.clocks_rename,restrictResets_clocks]
    rintro _ ⟨c,⟨_,hc⟩,rfl⟩
    exact ((hs.2.2 M hm).1 _ hc).1

theorem states :
    Nat.card ↥(New).states ≤ 2 ^ (372 * literalFormulaSize root * formulaResolution root + 14) := by
  haveI := Set.finite_coe_iff.mpr (finiteTableau_states_finite (Clock := Clock) X root)
  refine le_trans (Nat.card_le_card_of_injective (fun x : ↥(New).states =>
    (⟨x.val,x.property.1⟩ : ↥(Old).states)) ?_) (finiteTableau_state_card_le X root)
  exact fun _ _ h => Subtype.ext (congrArg (fun u : ↥(Old).states => u.val) h)

theorem clocks :
    Nat.card ↥(New).clocks = ∑ u ∈ rootTemporalSignatures root, 2 * intervalResolution u.2.1 := by
  change Nat.card ↥((pool root : Finset Clock) : Set Clock) = _
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, pool_card]

def agree (root : Formula Var) (N : S) (α β : ClockValuation Clock) :=
  ∀ x ∈ N.freeClocks, β (layout root N x) = α x
variable {α β : ClockValuation Clock}

/-- A value read at the next step was either written by this reset or had
the same physical location before the step. Elapsing time preserves agreement. -/
theorem transport (hs : safe X root s) (hn : s.form.nextPart = some N)
    (ha : agree root s.generator α β) (δ : NNReal) :
    agree root N (ClockResetSet.elapse (s.incoming.resets.apply α) δ)
      (ClockResetSet.elapse ((enter root s).resets.apply β) δ) := by
  intro x hx
  suffices (outReset root s).apply β (layout root N x) = s.form.current.resets.apply α x by
    simp only [ClosureState.incoming,enter,ClockResetSet.elapse,this]
  unfold outReset
  rw [hn]
  have he := congrFun (ClockResetSet.apply_rename (layout root N)
    (restrictResets s.form.current.resets N.freeClocks) β) x
  rw [Function.comp_apply,restrictResets_apply _ _ _ x hx] at he
  refine he.trans ?_
  simp only [ClockResetSet.apply]
  cases h : s.form.current.resets.value x with
  | some => rfl
  | none =>
    have hfree : x ∈ s.generator.freeClocks := by
      apply frees hs
      refine .inr ⟨.inr ?_,?_⟩
      · simp only [hn];exact hx
      · rintro ⟨a,h'⟩; rw [h] at h';cases h'
    change β (layout root N x) = α x
    rw [← (hs.2.2 N hn).2 x hfree hx,ha x hfree]

def check (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (j : STLTableau.Judgement.Position P) (e : EdgeLabel Clock) (s : V) :=
  (∀ g ∈ e.guards,g.holds α) ∧ ∀ l ∈ Generated.labels s,l.holds σ P (e.resets.apply α) j

/-- Atomic observations are independent of the discarded resets. -/
theorem same (hs : safe X root s) (ha : agree root s.generator α β)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (j : STLTableau.Judgement.Position P) :
    check σ P α j s.incoming s ↔ check σ P β j (enter root s) s := by
  have g (a : Guard Clock) (h : a ∈ s.form.current.guards) :
      (a.rename (layout root s.generator)).holds β ↔ a.holds α := by
    simp only [Guard.holds,Guard.rename,ha _ (frees hs (.inl ⟨a,h,rfl⟩))]
  have atom (l : Local Clock Var) (hl : l ∈ Generated.labels s) :
      l.holds σ P (s.incoming.resets.apply α) j ↔
        l.holds σ P ((enter root s).resets.apply β) j := by
    apply Local.holds_congr_of_agree
    intro c hc
    have hh := hl.2
    cases l with
    | terminal | marker => cases hc
    | predicate p => cases p with
      | plain => cases hc
      | upper | bounded => cases hh
  constructor
  · rintro ⟨hg,hl⟩
    refine ⟨?_,fun l h => (atom l h).mp (hl l h)⟩
    rintro _ ⟨a,h,rfl⟩;exact (g a h).mpr (hg a h)
  rintro ⟨hg,hl⟩
  exact ⟨fun a h => (g a h).mp (hg _ ⟨a,h,rfl⟩),fun l h => (atom l h).mpr (hl l h)⟩
end
end STLTableau.Section4.Compact

/-! Cardinality, finiteness and actual clock support, including initial labels. -/
namespace STLTableau.Section4.Compact
open Section3 Finiteness RawFiniteness
noncomputable section
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]
variable (X : Set Var) (root : Formula Var)
local notation "New" => graph (Clock := Clock) X root

theorem total : Nat.card ↥(New).clocks ≤
    2 * literalFormulaSize root * Finiteness.formulaResolution root := by
  rw [clocks]
  calc
    _ ≤ ∑ _u ∈ rootTemporalSignatures root, 2 * Finiteness.formulaResolution root := by
      exact Finset.sum_le_sum (fun u hu =>
        Nat.mul_le_mul_left _ (signature_resolution_le root u hu))
    _ = (rootTemporalSignatures root).card * (2 * Finiteness.formulaResolution root) := by simp
    _ ≤ literalFormulaSize root * (2 * Finiteness.formulaResolution root) :=
      Nat.mul_le_mul_right _ ((root_temporal_signatures_card_le_plain root).trans
        (root_inventory_card_le_literal_size root))
    _ = _ := by ring

/-- Exactly one fewer clock per distinct temporal signature. -/
theorem saved_names :
    Nat.card ↥(New).clocks + (rootTemporalSignatures root).card =
      Nat.card ↥(finiteTableau (Clock := Clock) X root).clocks := by
  rw [clocks, finiteTableau_clocks_exact, Finset.sum_add_distrib]
  simp

theorem graph_finite : (New).states.Finite ∧ (New).clocks.Finite ∧ (New).edges.Finite ∧
    (New).initial.Finite ∧ (New).final.Finite := by
  have h : (New).states.Finite :=
    (finiteTableau_states_finite (Clock := Clock) X root).subset (fun _ hs => hs.1)
  refine ⟨h,Finset.finite_toSet _,?_,?_,h.subset (fun _ hs => hs.2)⟩
  · refine ((h.prod h).image (fun p => (p.1,enter root p.2,p.2))).subset ?_
    rintro ⟨s,e,t⟩ he
    exact ⟨(s,t),⟨he.1,he.2.1⟩,congrArg (fun l => (s,l,t)) he.2.2.2.symm⟩
  refine (h.image (fun s => (enter root s,s))).subset ?_
  rintro ⟨e,s⟩ he
  exact ⟨s,he.1,congrArg (fun l => (l,s)) he.2.2.symm⟩

theorem actual_support (s : ClosureState Clock Var) (e : EdgeLabel Clock)
    (h : (e, s) ∈ (New).initial ∨ ∃ t, (t, e, s) ∈ (New).edges) :
    (∀ g ∈ e.guards, g.clock ∈ (New).clocks) ∧ e.resets.clocks ⊆ (New).clocks := by
  rcases h with hi | ⟨t,ht⟩
  · rw [show e = enter root s from hi.2.2]; exact support hi.1
  rw [show e = enter root s from ht.2.2.2]; exact support ht.2.1

end
end STLTableau.Section4.Compact
