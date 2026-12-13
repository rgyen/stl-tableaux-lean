/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.ModelChecking.Reduction.RawCanonicalModelChecking

/-! Robustness at an ordinary canonical goal on a given signal. -/

namespace STLTableau.Section4.RawFiniteness
open Section3 Finiteness HybridAutomaton
variable {Clock Var Mode Label : Type*} [DecidableEq Clock] [Infinite Clock]
variable (X : Set Var)
section Robust
variable (φ : Formula Var) (ε : ℝ)
local notation "Q" => Formula.robustCounterInput φ ε
local notation "U" => finiteTableau (Clock := Clock) X (Subtype.val (Formula.robustCounterInput φ ε))

theorem canonical_robust_goal_upper_bound (H : HybridAutomaton Mode Label Var)
    (hX : X.Finite) (vars : ∀ x ∈ rootVariables (Q).val, x ∈ X)
    (nonStrict : ∀ a, Formula.IsSubformula (.atom a) φ → a.relation = .ge)
    (σ : FiniteSignal Var) :
    (U).CanonicalReaches H (canonicalReady X Q hX vars) σ →
      H.IsPrelimTrajectory σ ∧ σ.Robustness φ ⟨0,le_rfl,σ.horizon_pos⟩ ≤ (ε : EReal) := by
  intro goal
  obtain ⟨trajectory,truth⟩ := canonical_goal_formula (Clock := Clock) X Q H hX vars
    (Formula.closedTableauInput_atoms_ge _) σ goal
  exact ⟨trajectory,Formula.robustness_le_of_satisfies_robustCounterInput φ ε nonStrict σ _ truth⟩

end Robust
end STLTableau.Section4.RawFiniteness
