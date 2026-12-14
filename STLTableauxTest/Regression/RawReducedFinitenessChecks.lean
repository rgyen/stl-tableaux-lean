/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Counterexamples.RawAtomicGrowth
import STLTableaux.Finiteness.Correctness.RawFiniteTableau

/-! The raw accumulation counterexample does not refute the paper's reduced
finite tableau. Both facts hold on the exact same signal and stable partition.
The fixed palette below depends only on the fixed root formula. -/
namespace STLTableau.Section4.RawFiniteness
open Section3
open Section3.RawAccumulation

-- A family has room for the joint current bound and a single vacant slot.
open Finiteness in
example {Var : Type*} (root : Formula Var) (kind : TemporalKind) (I : TimeInterval)
    (φ : Formula Var) (hs : (kind, I, φ) ∈ rootTemporalSignatures root) :
    (SlotFrame.familySlots (rootSlotTriples (Clock := ℕ) root) kind I φ).card =
      intervalResolution I + 1 :=
  rootSlot_family_card root kind I φ hs

-- Check the sharp bounds before weakening them to a uniform per-side test.
open Finiteness Finiteness.SideBounds in
example {Var : Type*} (s : ClosureState ℕ Var) (h : Selected s)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) :
    (family s.generator kind I φ true).card ≤ intervalResolution I ∧
    (family s.generator kind I φ false).card = 0 ∧
    (family s.form.current kind I φ true).card ≤ intervalResolution I ∧
    (family s.form.current kind I φ false).card ≤ 1 ∧
    ∀ M, s.form.nextPart = some M →
      (family M kind I φ true).card ≤ intervalResolution I ∧
      (family M kind I φ false).card = 0 :=
  ⟨(h.1 kind I φ).1, Nat.eq_zero_of_le_zero (h.1 kind I φ).2,
    (h.2.1 kind I φ).1, (h.2.1 kind I φ).2, fun M hn =>
      ⟨(h.2.2 M hn kind I φ).1, Nat.eq_zero_of_le_zero (h.2.2 M hn kind I φ).2⟩⟩

-- Count owners on the physical support. A right name may occur in
-- several inventory records, but the allocation gives it one owner.
open Finiteness in
private def owners (φ : Formula Unit) (M : Section3.StateForm ℕ Unit) : Prop :=
  ∃ ρ : ClockRoles ℕ (RootSlot φ),
    (∀ x ∈ (Section3.TransitionForm.ofState M).allClocks, ∃ s r, ρ x = some (s,r) ∧
      SharedSpare.Fits s r x) ∧
    ∀ kind I ψ, (usedSlots φ M ρ kind I ψ).card ≤ intervalResolution I

open Finiteness in
private theorem owners_of_budget {φ : Formula Unit} {M : Section3.StateForm ℕ Unit}
    (h : WithinBudget φ M) : owners φ M := by
  obtain ⟨_,e,_,f,_,_,hc,hb⟩ := h
  exact ⟨f.role ∘ e.symm,hc,hb⟩

example (φ : Formula Unit) (s : ClosureState ℕ Unit) (h : Certified φ s) :
    Finiteness.SideBounds.Joint s.form.current ∧ owners φ s.generator ∧
    ∀ M, s.form.nextPart = some M → owners φ M :=
  ⟨h.1.2, owners_of_budget h.2.1, fun M hm => owners_of_budget (h.2.2 M hm)⟩

-- One left name per regular slot and a single shared right name per signature.
open Finiteness in
example {Var : Type*} {φ : Formula Var} (u : SharedSpare.Sig φ) :
    SharedSpare.L (Clock := ℕ) (root := φ) ⟨u,Fin.last _⟩ ∉ RawFiniteness.finiteRootClocks φ :=
  SharedSpare.absent u

open Finiteness in
example {Var : Type*} (X : Set Var) (φ : Formula Var) :
    Nat.card ↥(finiteTableau (Clock := ℕ) X φ).clocks =
      ∑ u ∈ rootTemporalSignatures φ, (2 * intervalResolution u.2.1 + 1) :=
  finiteTableau_clocks_exact X φ

open Finiteness in
example {Var : Type*} (φ : Formula Var) :
    (SharedSpare.pairs (Clock := ℕ) φ).card ≤ 4 * literalFormulaSize φ * formulaResolution φ :=
  SharedSpare.pairs_card φ

-- The same run carries both the occupancy certificate and the alternating assignment.
open Finiteness in
example {Var : Type*} (X : Set Var) (φ : Formula Var) (ready : φ.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (stable : σ.StablePartition φ P)
    (truth : σ.Satisfies φ ⟨0, le_rfl, σ.horizon_pos⟩) :
    ∃ p : Path ℕ (ClosureState ℕ Var),
      p.run (finiteTableau X φ) ∧ p.accepting (finiteTableau X φ) ∧
      Subgraph.AllStates {s | Certified φ s ∧ Assigned φ σ P s} p ∧
      ∀ β, (p.trace Generated.labels Generated.labels_finite).holds σ P β ⟨0, by omega⟩ :=
  finiteTableau_alternating_allocation X φ ready σ P stable truth

-- Compare to the private triples of bd33869 for the same signatures.
open Finiteness in
example {Var : Type*} (X : Set Var) (φ : Formula Var) :
    Nat.card ↥(finiteTableau (Clock := ℕ) X φ).clocks +
      3 * (rootTemporalSignatures φ).card ≤
      3 * (∑ sig ∈ rootTemporalSignatures φ, (intervalResolution sig.2.1 + 1)) := by
  rw [finiteTableau_clocks_exact, Finset.mul_sum, Nat.mul_comm 3,
    ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro sig _
  have hp := interval_resolution_pos sig.2.1
  omega

example (n : ℕ) :
    (Finiteness.Subgraph.restrict (finiteTableau (Clock := ℕ) Set.univ (root Delayed.atom))
      {s | Certified (root Delayed.atom) s}).recognizes
      Generated.labels_finite (Delayed.signal n) (Delayed.partition n) := by
  have hs := Delayed.partition_stable n
  exact (certified_recognizes_iff _ _ (root_ready (.atom _)) _ _ hs).mpr
    (finiteTableau_complete _ _ (root_ready (.atom _)) _ _ hs (Delayed.initially_satisfied n))

-- Both restrictions retain recognition on the same delayed signals and partitions.
example (n : ℕ) :
    (sideBoundedTableau (Clock := ℕ) Set.univ (root Delayed.atom)).recognizes
      Generated.labels_finite (Delayed.signal n) (Delayed.partition n) ∧
    (Finiteness.Subgraph.restrict (finiteTableau (Clock := ℕ) Set.univ (root Delayed.atom))
      {s | Finiteness.SideBounds.Separate s}).recognizes
      Generated.labels_finite (Delayed.signal n) (Delayed.partition n) := by
  have hs := Delayed.partition_stable n
  have ht := Delayed.initially_satisfied n
  exact ⟨(sideBoundedTableau_recognizes_iff _ _ (root_ready (.atom _)) _ _ hs).mpr ht,
    (separate_recognizes_iff _ _ (root_ready (.atom _)) _ _ hs).mpr
      (finiteTableau_complete _ _ (root_ready (.atom _)) _ _ hs ht)⟩

-- Check the actual bounds, including the constants in the final theorem statements.
open Finiteness in
example {Var : Type*} (X : Set Var) (φ : Formula Var) :
    Nat.card ↥(finiteTableau (Clock := ℕ) X φ).clocks ≤
      literalFormulaSize φ * (2 * formulaResolution φ + 1) ∧
    Nat.card ↥(finiteTableau (Clock := ℕ) X φ).clocks ≤
      3 * literalFormulaSize φ * formulaResolution φ ∧
    Nat.card ↥(finiteTableau (Clock := ℕ) X φ).states ≤
      2 ^ (372 * literalFormulaSize φ * formulaResolution φ + 14) :=
  ⟨finiteTableau_clock_card_le_size X φ, finiteTableau_clock_card_le X φ,
    finiteTableau_state_card_le X φ⟩

example (n : ℕ) :
    (finiteTableau (Clock := Nat) Set.univ (root Delayed.atom)).recognizes
      Generated.labels_finite (Delayed.signal n) (Delayed.partition n) :=
  finiteTableau_complete Set.univ (root Delayed.atom) (root_ready (.atom _))
    (Delayed.signal n) (Delayed.partition n)
    (Delayed.partition_stable n) (Delayed.initially_satisfied n)

/-- The same fixed formula, same fixed palette and same partition distinguish
raw minimal closures from the reduced finite tableau. No partition change
is needed for the positive reduced-finiteness conclusion. -/
example :
    let Q := finiteRootClocks (Clock := Nat) (root Delayed.atom)
    let n := Q.card + 1
    (finiteTableau (Clock := Nat) Set.univ (root Delayed.atom)).recognizes
      Generated.labels_finite (Delayed.signal n) (Delayed.partition n) ∧
    (∀ p : Path Nat (ClosureState Nat Unit),
      p.run (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial) →
      p.accepting (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial) →
      (p.trace Generated.labels Generated.labels_finite).holds
        (Delayed.signal n) (Delayed.partition n) (fun _ => 0)
        ⟨0, by simp [Delayed.partition_size]⟩ →
      ∃ s, Occurs s p ∧ ¬ s.form.allClocks ⊆ (Q : Set Nat)) := by
  dsimp only
  constructor
  · exact finiteTableau_complete Set.univ (root Delayed.atom) (root_ready (.atom _)) _ _
      (Delayed.partition_stable _) (Delayed.initially_satisfied _)
  · intro p hrun hacc htrace
    exact no_fixed_palette_for_atomic_state_forms _ p hrun.2.2.1 hacc htrace

end STLTableau.Section4.RawFiniteness
