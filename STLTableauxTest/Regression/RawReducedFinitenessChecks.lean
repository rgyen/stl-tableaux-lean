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

-- A family has room for the input origins, one upper event and a vacant slot.
open Finiteness in
example {Var : Type*} (root : Formula Var) (kind : TemporalKind) (I : TimeInterval)
    (φ : Formula Var) (hs : (kind, I, φ) ∈ rootTemporalSignatures root) :
    (SlotFrame.familySlots (rootSlotTriples (Clock := ℕ) root) kind I φ).card =
      intervalResolution I + 2 :=
  rootSlot_family_card root kind I φ hs

-- Check the actual bounds, including the constants in the final theorem statements.
open Finiteness in
example {Var : Type*} (X : Set Var) (φ : Formula Var) :
    Nat.card ↥(finiteTableau (Clock := ℕ) X φ).clocks ≤
      9 * literalFormulaSize φ * formulaResolution φ ∧
    Nat.card ↥(finiteTableau (Clock := ℕ) X φ).states ≤
      2 ^ (772 * literalFormulaSize φ * formulaResolution φ + 14) :=
  ⟨finiteTableau_clock_card_le X φ, finiteTableau_state_card_le X φ⟩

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
