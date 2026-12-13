/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.ModelChecking.Reduction.HatModelChecking

/-! Goal reachability from a source execution with direct initialization. -/

namespace STLTableau.Section4.RawFiniteness
open Section3 Finiteness HybridAutomaton Tableau
variable {Clock Var Mode Label : Type*} [DecidableEq Clock] [Infinite Clock]
variable (X : Set Var)

variable (root : Formula.NormalizedInput Var) (H : HybridAutomaton Mode Label Var)
variable (hX : X.Finite) (vars : ∀ x ∈ rootVariables root.val, x ∈ X)
local notation "U" => finiteTableau (Clock := Clock) X root.val

/-- A satisfying full system execution produces an ordinary goal path. The
fixed-horizon extension premise is needed only for the converse existence claim. -/
theorem hat_goal_of_formula (σ : FiniteSignal Var)
    (nonStrict : ∀ a, Formula.IsSubformula (.atom a) root.val → a.relation = .ge)
    (functions : ∀ a, Formula.IsSubformula (.atom a) root.val → Continuous a.function)
    (sys : H.PrelimExecution σ) (full : sys.ReachesHorizon)
    (direct : sys.initialState = sys.start ⟨0, sys.nonempty⟩) (n : ℕ)
    (bounded : ∀ (k : Fin sys.count) (live : k.val + 1 < sys.count),
      H.BoundedZeroTime n (sys.finish k) (sys.start ⟨k.val + 1, live⟩))
    (flows : H.ContinuousFlows) (fv : σ.HasFiniteVariability root.val)
    (truth : σ.Satisfies root.val ⟨0, le_rfl, σ.horizon_pos⟩) :
    (U).HatReaches (H.boundedZeroTimeExtension n) (canonicalReady X root hX vars) σ.horizon :=
  hat_of_canonical X root _ hX vars (canonical_goal_of_formula X root H hX vars nonStrict
    functions σ sys full direct n bounded flows fv truth)

end STLTableau.Section4.RawFiniteness
