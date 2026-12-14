/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.ModelChecking.Reduction.PhysicalHatModelChecking
import STLTableauxTest.Regression.RawCanonicalModelCheckingChecks

/-! Reuse the one-flow system and constant signal from the symbolic tests.
One temporal signature at resolution one needs two physical clocks. -/
namespace PhysicalModelCheckingChecks
open STLTableau STLTableau.Section4 STLTableau.Section4.Finiteness
open Compact.HA RawCanonicalModelCheckingChecks

private def interval : TimeInterval := .bounded ⟨0, 1, le_rfl, zero_lt_one⟩
private def input : Formula.NormalizedInput Unit :=
  ⟨Formula.eventually interval (.atom atom), .eventually interval (.atom atom)⟩
local notation "X" => (Set.univ : Set Unit)
local notation "G" => Compact.graph (Clock := ℕ) X input.val
local notation "ready" => canonicalReady (Clock := ℕ) X input Set.finite_univ (by simp)
local notation "system" => H.boundedZeroTimeExtension 1

private theorem two_clocks : Nat.card ↥(G).clocks = 2 := by
  rw [Compact.clocks]
  simp [input, Formula.eventually, rootTemporalSignatures,
    RootTemporalInventory.rootEventualSignatures, RootTemporalInventory.literalEventualAtRoot,
    RootTemporalInventory.rootAlwaysSignatures, intervalResolution, interval]

/-- One shared real coordinate, two tableau clocks, a global clock and
(for the composition) the private residence clock. -/
example : coordinates ((G).canonicalAutomaton ready σ.horizon) = 4 ∧
    coordinates ((G).hatAutomaton ready σ.horizon) = 5 ∧
    coordinates ((G).hatProduct system ready σ.horizon) = 5 := by
  obtain ⟨a, b, c, _⟩ := dimensions G ready system σ.horizon
  rw [a, b, c, two_clocks, show (G).realVariables = X from rfl]
  simp [Nat.card_eq_fintype_card]

private theorem only_input_atom (a : AtomicProposition Unit)
    (ha : Formula.IsSubformula (.atom a) input.val) : a = atom := by
  change Formula.IsSubformula (.atom a) (.until interval .truth (.atom atom)) at ha
  cases ha with
  | until_left h => cases h
  | until_right h => cases h; rfl

/-- A real goal of the physical product, obtained from the concrete flow. -/
example : (G).HatReaches system ready σ.horizon := by
  apply hat_of_canonical X input system Set.finite_univ (by simp)
  apply canonical_goal_of_formula (Clock := ℕ) X input H Set.finite_univ (by simp)
    (by intro a ha; rw [only_input_atom a ha]; rfl)
    (by intro a ha; rw [only_input_atom a ha]; exact continuous_apply (0 : Fin 1))
    σ execution covers_horizon rfl 1
    (by intro i hi; have := i.isLt; change i.val < 1 at this; change i.val + 1 < 1 at hi; omega)
    continuous_flows
  · apply input.property.hasFiniteVariability_of_atoms
    intro a ha
    rw [only_input_atom a ha]
    exact finite_variability
  · apply (σ.satisfies_eventually_iff interval (.atom atom) _).2
    refine ⟨⟨0, le_rfl, σ.horizon_pos⟩, ?_, ?_⟩
    · change (0 : ℝ) ≤ 0 - 0 ∧ (0 : ℝ) - 0 ≤ 1
      norm_num
    · change (1 : ℝ) ≥ 0
      norm_num

/-- The physical counter-input also produces a standard goal for threshold two. -/
example :
    let Q := Formula.robustCounterInput root.val 2
    (Compact.graph (Clock := ℕ) X Q.val).HatReaches system
      (canonicalReady X Q Set.finite_univ (by simp)) σ.horizon := by
  apply hat_of_canonical X _ system Set.finite_univ (by simp)
  apply canonical_goal_of_formula (Clock := ℕ) X _ H Set.finite_univ (by simp)
    (Formula.closedTableauInput_atoms_ge _)
    (root.val.robustCounterInput_functions_continuous 2
      (by intro a ha; rw [only_atom a ha]; rfl)
      (by intro a ha; rw [only_atom a ha]; exact continuous_apply (0 : Fin 1)))
    σ execution covers_horizon rfl 1
    (by intro i hi; have := i.isLt; change i.val < 1 at this; change i.val + 1 < 1 at hi; omega)
    continuous_flows (robust_finite_variability 2)
  apply Formula.satisfies_robustCounterInput_of_violation
  change ¬ ((1 : ℝ) - 2 ≥ 0)
  norm_num

end PhysicalModelCheckingChecks
