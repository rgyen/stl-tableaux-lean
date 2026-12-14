/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Correctness.OrientedRecognition
import STLTableaux.Closure.Counterexamples.RawAtomicGrowth

/-! Check both opening choices, the fixed input priority and recognition. -/
namespace STLTableau.Section4.Orient
open Section3 Finiteness RawFiniteness

example : 0 ∈ leftChoices (∅ : Finset ℕ) 0 1 ∧ 1 ∈ leftChoices (∅ : Finset ℕ) 0 1 := by decide
example : 0 ∉ leftChoices ({0} : Finset ℕ) 0 1 ∧ 1 ∈ leftChoices ({0} : Finset ℕ) 0 1 := by decide
example : leftChoices ({0, 1} : Finset ℕ) 0 1 = ∅ := by decide

-- With private names 0, 1 and shared name 2, the rows are (1, 2) and (2, 0).
example : chooseRight (∅ : Finset ℕ) 1 2 = some 1 ∧
    chooseRight (∅ : Finset ℕ) 2 0 = some 2 := by decide
example : chooseRight ({1} : Finset ℕ) 1 2 = some 2 ∧
    chooseRight ({2} : Finset ℕ) 2 0 = some 0 := by decide
example : chooseRight ({1, 2} : Finset ℕ) 1 2 = none := by decide

-- The same blocked set gives different results depending on when 1 was occupied.
example : freshRight ∅ ({1} : Finset ℕ) 1 2 = none ∧
    freshRight {1} ({1} : Finset ℕ) 1 2 = some 2 := by decide

variable {Var : Type*} (X : Set Var) (φ : Formula Var)
local notation "G" => graph (Clock := ℕ) X φ

example : Nat.card ↥(G).clocks = ∑ u ∈ rootTemporalSignatures φ,
    (2 * intervalResolution u.2.1 + 1) := clocks_exact X φ

example : Nat.card ↥(G).clocks ≤ literalFormulaSize φ * (2 * formulaResolution φ + 1) ∧
    Nat.card ↥(G).states ≤ 2 ^ (281 * literalFormulaSize φ * formulaResolution φ + 10) :=
  ⟨clocks_le X φ, (state_bound X φ).2⟩

example (ready : φ.MixedReady) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (stable : σ.StablePartition φ P) :
    (G).recognizes Generated.labels_finite σ P ↔
      (finiteTableau (Clock := ℕ) X φ).recognizes Generated.labels_finite σ P :=
  same_recognition X φ ready σ P stable

open Section3.RawAccumulation in
example (n : ℕ) :
    (graph (Clock := ℕ) Set.univ (root Delayed.atom)).recognizes
      Generated.labels_finite (Delayed.signal n) (Delayed.partition n) :=
  complete _ _ (root_ready (.atom _)) _ _ (Delayed.partition_stable n)
    (Delayed.initially_satisfied n)

end STLTableau.Section4.Orient
