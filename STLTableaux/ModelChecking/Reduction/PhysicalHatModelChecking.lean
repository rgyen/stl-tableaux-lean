/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Automata.Composition.HatSystemExtension
import STLTableaux.Automata.Translation.HatGoal
import STLTableaux.Automata.Translation.HatReverse
import STLTableaux.Automata.Translation.PhysicalClockCounts
import STLTableaux.ModelChecking.Reduction.PhysicalCanonicalModelChecking

/-! Theorem 5.7 and Corollary 5.8 for ordinary finite goal reachability.
The bounded versions also count all added coordinates of the product. -/
namespace STLTableau.Section4.Compact.HA
open Section3 Finiteness HybridAutomaton Tableau
variable {Clock Var Mode Label : Type*} [DecidableEq Clock] [Infinite Clock]
variable (X : Set Var)

section Input
variable (root : Formula.NormalizedInput Var) (H : HybridAutomaton Mode Label Var)
variable (hX : X.Finite) (vars : ∀ x ∈ rootVariables root.val, x ∈ X)
local notation "U" => graph (Clock := Clock) X root.val

theorem hat_of_canonical {σ : FiniteSignal Var}
    (r : (U).CanonicalReaches H (canonicalReady X root hX vars) σ) :
    (U).HatReaches H (canonicalReady X root hX vars) σ.horizon := by
  obtain ⟨e, d, goal⟩ := r
  exact d.hatGoalPath (fun l q hi => graph_initial_nonterminal X root.val
    (e := (l, q.val)) hi) (d.monitor_goal_of_jointGoal goal)

/-- Reverse direction on every system extension of an individual goal path. -/
theorem hat_path_formula {τ : ℝ} {σ : FiniteSignal Var}
    (nonStrict : ∀ a, Formula.IsSubformula (.atom a) root.val → a.relation = .ge)
    {a b : ((U).hatProduct H (canonicalReady X root hX vars) τ).State}
    (p : ((U).hatProduct H (canonicalReady X root hX vars) τ).PhysicalPath a b)
    (initial : a.val ∈ ((U).hatProduct H (canonicalReady X root hX vars) τ).initial)
    (goal : b.val.1.2 = (U).hatGoal) (horizon : σ.horizon = τ)
    (observed : p.Follows (leftVar (U).hatSystemName (U).hatMonitorName) σ 0) :
    σ.Satisfies root.val ⟨0, le_rfl, σ.horizon_pos⟩ := by
  subst τ
  obtain ⟨e, acc⟩ := canonical_of_hat_path p initial goal rfl observed
  obtain ⟨P, _, rec⟩ :=
    (canonical_translation_correctness (Clock := Clock) X root hX vars nonStrict σ).2.2 e acc
  exact graph_sound X root.val σ P rec

theorem hat_goal_formula {τ : ℝ}
    (nonStrict : ∀ a, Formula.IsSubformula (.atom a) root.val → a.relation = .ge)
    (extend : (U).HatSystemExtends H (canonicalReady X root hX vars) τ)
    (reach : (U).HatReaches H (canonicalReady X root hX vars) τ) :
    ∃ σ : FiniteSignal Var, σ.horizon = τ ∧ H.IsPrelimTrajectory σ ∧
      σ.Satisfies root.val ⟨0, le_rfl, σ.horizon_pos⟩ := by
  obtain ⟨a, b, init, path, goal⟩ := reach
  obtain ⟨p⟩ := physicalPath_of_finite _ path
  obtain ⟨σ, horizon, full, observed⟩ := extend a b init goal p
  exact ⟨σ, horizon, full, hat_path_formula X root H hX vars nonStrict p init goal horizon observed⟩

end Input

section Boolean
variable (φ : Formula Var) (ready : (Formula.neg φ).normalizeForTableau.NormalizedReady)
local notation "N" => Formula.normalizeForTableau (Formula.neg φ)
local notation "Q" => (Subtype.mk N ready : Formula.NormalizedInput Var)
local notation "U" => graph (Clock := Clock) X N

theorem hat_model_checking (H : HybridAutomaton Mode Label Var) (τ : ℝ) (n : ℕ)
    (hX : X.Finite) (vars : ∀ x ∈ rootVariables N, x ∈ X)
    (nonStrict : ∀ a, Formula.IsSubformula (.atom a) N → a.relation = .ge)
    (functions : ∀ a, Formula.IsSubformula (.atom a) N → Continuous a.function)
    (flows : H.ContinuousFlows)
    (bounded : ∀ σ : FiniteSignal Var, σ.horizon = τ →
      ∀ e : H.PrelimExecution σ, e.ReachesHorizon →
        ∀ (k : Fin e.count) (live : k.val + 1 < e.count),
          H.BoundedZeroTime n (e.finish k) (e.start ⟨k.val + 1, live⟩))
    (extend : (U).HatSystemExtends (H.withInitialJumpClosure.boundedZeroTimeExtension n)
      (canonicalReady X Q hX vars) τ) :
    let reach := (U).HatReaches (H.withInitialJumpClosure.boundedZeroTimeExtension n)
      (canonicalReady X Q hX vars) τ
    (reach → ∃ σ : FiniteSignal Var, σ.horizon = τ ∧ H.IsPrelimTrajectory σ ∧
      ¬ σ.Satisfies φ ⟨0, le_rfl, σ.horizon_pos⟩) ∧
    (¬ reach → ∀ σ : FiniteSignal Var, σ.horizon = τ → H.IsPrelimTrajectory σ →
      σ.HasFiniteVariability φ → σ.Satisfies φ ⟨0, le_rfl, σ.horizon_pos⟩) := by
  constructor
  · intro goal
    obtain ⟨σ, horizon, full, truth⟩ := hat_goal_formula X Q _ hX vars nonStrict extend goal
    exact ⟨σ, horizon, (H.initialJumpClosure_trajectory_iff σ).mp
      ((H.withInitialJumpClosure.boundedZeroTimeExtension_trajectory_iff n σ).mp full),
      (Formula.satisfies_normalizeViolation φ σ _).mp truth⟩
  · intro absent
    apply (canonical_model_checking (Clock := Clock) X φ ready H τ n hX vars nonStrict functions
      flows bounded).2
    rintro ⟨σ, horizon, witness⟩
    exact absent (horizon ▸ hat_of_canonical X Q _ hX vars witness)
end Boolean

section Robust
variable (φ : Formula Var) (ε : ℝ)
local notation "Q" => Formula.robustCounterInput φ ε
local notation "U" =>
  graph (Clock := Clock) X (Subtype.val (Formula.robustCounterInput φ ε))

theorem hat_robust_model_checking (H : HybridAutomaton Mode Label Var) (τ : ℝ) (n : ℕ)
    (hX : X.Finite) (vars : ∀ x ∈ rootVariables (Q).val, x ∈ X)
    (nonStrict : ∀ a, Formula.IsSubformula (.atom a) φ → a.relation = .ge)
    (functions : ∀ a, Formula.IsSubformula (.atom a) φ → Continuous a.function)
    (flows : H.ContinuousFlows)
    (bounded : ∀ σ : FiniteSignal Var, σ.horizon = τ →
      ∀ e : H.PrelimExecution σ, e.ReachesHorizon →
        ∀ (k : Fin e.count) (live : k.val + 1 < e.count),
          H.BoundedZeroTime n (e.finish k) (e.start ⟨k.val + 1, live⟩))
    (extend : (U).HatSystemExtends (H.withInitialJumpClosure.boundedZeroTimeExtension n)
      (canonicalReady X Q hX vars) τ) :
    let reach := (U).HatReaches (H.withInitialJumpClosure.boundedZeroTimeExtension n)
      (canonicalReady X Q hX vars) τ
    (reach → ∃ σ : FiniteSignal Var, σ.horizon = τ ∧ H.IsPrelimTrajectory σ ∧
      σ.Robustness φ ⟨0, le_rfl, σ.horizon_pos⟩ ≤ (ε : EReal)) ∧
    (¬ reach → ∀ σ : FiniteSignal Var, σ.horizon = τ → H.IsPrelimTrajectory σ →
      σ.HasFiniteVariability (Q).val →
      (ε : EReal) ≤ σ.Robustness φ ⟨0, le_rfl, σ.horizon_pos⟩) := by
  constructor
  · intro goal
    obtain ⟨σ, horizon, full, truth⟩ :=
      hat_goal_formula X Q _ hX vars (Formula.closedTableauInput_atoms_ge _) extend goal
    exact ⟨σ, horizon, (H.initialJumpClosure_trajectory_iff σ).mp
      ((H.withInitialJumpClosure.boundedZeroTimeExtension_trajectory_iff n σ).mp full),
      Formula.robustness_le_of_satisfies_robustCounterInput φ ε nonStrict σ _ truth⟩
  · intro absent
    apply (canonical_robust_model_checking (Clock := Clock) X φ ε H τ n hX vars nonStrict functions
      flows bounded).2
    rintro ⟨σ, horizon, witness⟩
    exact absent (horizon ▸ hat_of_canonical X Q _ hX vars witness)
end Robust

end STLTableau.Section4.Compact.HA

/-! The actual normalized system used in the reachability query keeps
the source variable type. Both corollaries discharge the path-dependent
extension obligation with the original system-only property. -/
namespace STLTableau.Section4.Compact.HA
open Section3 Finiteness HybridAutomaton Tableau
variable {Clock Var Mode Label : Type*} [DecidableEq Clock] [Infinite Clock]
variable (X : Set Var)

section Boolean
variable (φ : Formula Var) (ready : (Formula.neg φ).normalizeForTableau.NormalizedReady)
local notation "N" => Formula.normalizeForTableau (Formula.neg φ)
local notation "Q" => (Subtype.mk N ready : Formula.NormalizedInput Var)
local notation "U" => graph (Clock := Clock) X N

theorem bounded_hat_model_checking (H : HybridAutomaton Mode Label Var) (τ : ℝ) (n : ℕ)
    (hX : X.Finite) (vars : ∀ x ∈ rootVariables N, x ∈ X)
    (nonStrict : ∀ a, Formula.IsSubformula (.atom a) N → a.relation = .ge)
    (functions : ∀ a, Formula.IsSubformula (.atom a) N → Continuous a.function)
    (flows : H.ContinuousFlows)
    (bounded : ∀ σ : FiniteSignal Var, σ.horizon = τ →
      ∀ e : H.PrelimExecution σ, e.ReachesHorizon →
        ∀ (k : Fin e.count) (live : k.val + 1 < e.count),
          H.BoundedZeroTime n (e.finish k) (e.start ⟨k.val + 1, live⟩))
    (extend : H.ExtendsToHorizon τ) :
    let h := canonicalReady (Clock := Clock) X Q hX vars
    let system := H.withInitialJumpClosure.boundedZeroTimeExtension n
    let reach := (U).HatReaches system h τ
    coordinates ((U).hatProduct system h τ) ≤ Nat.card Var + budget (Q).val + 2 ∧
    (reach → ∃ σ : FiniteSignal Var, σ.horizon = τ ∧ H.IsPrelimTrajectory σ ∧
      ¬ σ.Satisfies φ ⟨0, le_rfl, σ.horizon_pos⟩) ∧
    (¬ reach → ∀ σ : FiniteSignal Var, σ.horizon = τ → H.IsPrelimTrajectory σ →
      σ.HasFiniteVariability φ → σ.Satisfies φ ⟨0, le_rfl, σ.horizon_pos⟩) := by
  have h := canonicalReady (Clock := Clock) X Q hX vars
  exact ⟨(physical_bounds X (Q).val h
    (H.withInitialJumpClosure.boundedZeroTimeExtension n) τ).2.2.1,
    hat_model_checking X φ ready H τ n hX vars nonStrict functions flows bounded
      (hat_extends_of_source_system n extend)⟩

end Boolean

section Robust
variable (φ : Formula Var) (ε : ℝ)
local notation "Q" => Formula.robustCounterInput φ ε
local notation "U" =>
  graph (Clock := Clock) X (Subtype.val (Formula.robustCounterInput φ ε))

theorem bounded_hat_robust_model_checking (H : HybridAutomaton Mode Label Var) (τ : ℝ) (n : ℕ)
    (hX : X.Finite) (vars : ∀ x ∈ rootVariables (Q).val, x ∈ X)
    (nonStrict : ∀ a, Formula.IsSubformula (.atom a) φ → a.relation = .ge)
    (functions : ∀ a, Formula.IsSubformula (.atom a) φ → Continuous a.function)
    (flows : H.ContinuousFlows)
    (bounded : ∀ σ : FiniteSignal Var, σ.horizon = τ →
      ∀ e : H.PrelimExecution σ, e.ReachesHorizon →
        ∀ (k : Fin e.count) (live : k.val + 1 < e.count),
          H.BoundedZeroTime n (e.finish k) (e.start ⟨k.val + 1, live⟩))
    (extend : H.ExtendsToHorizon τ) :
    let h := canonicalReady (Clock := Clock) X Q hX vars
    let system := H.withInitialJumpClosure.boundedZeroTimeExtension n
    let reach := (U).HatReaches system h τ
    coordinates ((U).hatProduct system h τ) ≤ Nat.card Var + budget (Q).val + 2 ∧
    (reach → ∃ σ : FiniteSignal Var, σ.horizon = τ ∧ H.IsPrelimTrajectory σ ∧
      σ.Robustness φ ⟨0, le_rfl, σ.horizon_pos⟩ ≤ (ε : EReal)) ∧
    (¬ reach → ∀ σ : FiniteSignal Var, σ.horizon = τ → H.IsPrelimTrajectory σ →
      σ.HasFiniteVariability (Q).val →
      (ε : EReal) ≤ σ.Robustness φ ⟨0, le_rfl, σ.horizon_pos⟩) := by
  have h := canonicalReady (Clock := Clock) X Q hX vars
  exact ⟨(physical_bounds X (Q).val h
    (H.withInitialJumpClosure.boundedZeroTimeExtension n) τ).2.2.1,
    hat_robust_model_checking X φ ε H τ n hX vars nonStrict functions flows bounded
      (hat_extends_of_source_system n extend)⟩

end Robust

end STLTableau.Section4.Compact.HA
