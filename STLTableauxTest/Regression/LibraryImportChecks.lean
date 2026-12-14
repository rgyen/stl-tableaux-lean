/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableaux

/-! These examples use the finite tableau and model checking results through
`import STLTableaux`. -/
open STLTableau STLTableau.Section4.RawFiniteness

example {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]
    (X : Set Var) (root : Formula Var) :
    (finiteTableau (Clock := Clock) X root).states.Finite :=
  finiteTableau_states_finite X root

example {Var : Type*} (φ : Formula Var) (σ : FiniteSignal Var) (t : σ.Time) :
    σ.Satisfies φ.normalizeForTableau t ↔ σ.Satisfies φ t :=
  Formula.satisfies_normalizeForTableau φ σ t

-- Left branching and deterministic right selection on the same stable partition.
#check STLTableau.Section4.Orient.replay_event
#check STLTableau.Section4.Orient.same_recognition
#check STLTableau.Section4.Orient.recognizes_normalized_input

-- Theorem 5.7 and Corollary 5.8 for ordinary goal reachability.
#check STLTableau.Section4.RawFiniteness.hat_model_checking
#check STLTableau.Section4.RawFiniteness.hat_robust_model_checking

-- The canonical raw reduction used by the composed monitor.
#check STLTableau.Section4.RawFiniteness.canonical_model_checking
#check STLTableau.Section4.RawFiniteness.canonical_robust_model_checking

-- Physical graph, actual HA dimensions and bounded product reductions.
#check STLTableau.Section4.Compact.HA.ordinary_translation_correctness
#check STLTableau.Section4.Compact.HA.physical_bounds
#check STLTableau.Section4.Compact.HA.bounded_hat_model_checking
#check STLTableau.Section4.Compact.HA.bounded_hat_robust_model_checking
