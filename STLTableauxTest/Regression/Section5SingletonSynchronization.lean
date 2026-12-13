/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.ModelChecking.Reduction.RawCanonicalModelChecking

/-! The observed right-hand system flow at a singleton visit. -/
namespace STLTableau.Section4.Tableau
open HybridAutomaton
variable {Clock Var State Mode Label : Type*} {T : Tableau Clock Var State}
variable {H : HybridAutomaton Mode Label Var} {h : T.TranslationReady} {τ : ℝ}
/-- Even the last zero-duration visit has a positive right-hand system
subflow in the very execution used by forward completeness. -/
theorem CanonicalSynchronization.right_system_flow_at_visit
    {σ : FiniteSignal Var} {e : T.CanonicalExecution h τ σ}
    (d : CanonicalSynchronization H h τ e) (i : Fin e.n) :
    ∃ f : ObservedFlow H σ, f.beginTime = e.time i.castSucc ∧ f.start = d.sysStart i := by
  let g := d.system.observedFlow (d.owner i)
  let t := e.time i.castSucc
  have bounds : g.beginTime ≤ t ∧ t < g.endTime ∧ g.endTime ≤ g.endTime :=
    ⟨(d.bounds i).1, (d.bounds i).2.1, le_rfl⟩
  exact ⟨g.sliceAt t g.endTime bounds, g.sliceAt_begin _ _ _, rfl⟩

/-- Checking a pending singleton at the start of a positive observed system
flow establishes its signal value without another monitor transition. -/
theorem final_singleton_of_right_system_flow
    {σ : FiniteSignal Var} (f : ObservedFlow H σ) (t : σ.Time)
    (beginTime : f.beginTime = t.val) : f.start.val.2 = σ.value t := by
  have inside : t.val < f.endTime := by linarith [f.duration_eq, f.positive]
  have obs := f.observe t ⟨beginTime.le, inside⟩
  refine (obs.trans ((congrArg f.curve ?_).trans f.step.2.1)).symm
  apply Subtype.ext
  change t.val - f.beginTime = 0
  rw [beginTime, sub_self]

run_elab do
  for name in #[``CanonicalSynchronization.right_system_flow_at_visit,
      ``final_singleton_of_right_system_flow] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"
end STLTableau.Section4.Tableau
