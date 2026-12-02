/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.ModelChecking.Reduction.RawCanonicalModelChecking

/-! Section 5 proposal: check the system-idle exit at the level of labelled
product edges. The reverse lemma concerns a singleton followed by a positive
flow of an ordinary product execution. -/
namespace STLTableau.Section4.Tableau
open HybridAutomaton
variable {Clock Var State Mode Label : Type*} {T : Tableau Clock Var State}
variable {H : HybridAutomaton Mode Label Var} {h : T.TranslationReady} {τ : ℝ}
local notation "B" => T.canonicalProduct H h τ

private theorem propertyStep_of_idle_monitor_step (a b : (B).State)
    (idle : T.canonicalSystemState H h τ a = T.canonicalSystemState H h τ b)
    (step : (T.canonicalAutomaton h τ).DiscreteStep
      (T.canonicalMonitorState H h τ a) (T.canonicalMonitorState H h τ b)) :
    T.canonicalProductPropertyStep H h τ a.val b.val := by
  obtain ⟨m, src, dst, jump⟩ := step
  have edge : m.val = (a.val.1.2, m.val.2.1, b.val.1.2) :=
    Prod.ext src (Prod.ext rfl dst)
  have kept := congrArg Subtype.val idle
  have sysMode : a.val.1.1 = b.val.1.1 := congrArg (fun z : Mode × (Var → ℝ) => z.1) kept
  have monEdge : (a.val.1.2, m.val.2.1, b.val.1.2) ∈ (T.canonicalAutomaton h τ).edge :=
    edge ▸ m.property
  let label := m.val.2.1
  let p : {p // p ∈ (B).edge} :=
    ⟨(a.val.1, (none, some label), b.val.1),
      by exact ⟨by simp, sysMode, monEdge⟩⟩
  exact ⟨p, rfl, rfl, rfl, kept, m, edge, jump⟩

/-- Every forward witness admits an actual system-idle label on each
internal exit of zero duration. The original sequence of states is kept. -/
theorem CanonicalSynchronization.singletonExit_propertyStep
    {σ : FiniteSignal Var} {e : T.CanonicalExecution h τ σ}
    (d : CanonicalSynchronization H h τ e) (i : Fin (e.n - 1))
    (zero : e.duration ⟨i.val, by have := i.isLt; omega⟩ = 0) :
    T.canonicalProductPropertyStep H h τ
      (d.jointFinish ⟨i.val, by have := i.isLt; omega⟩
        (e.toTableauExecution.internal_finish_before i)).val
      (d.jointStart ⟨i.val + 1, by have := i.isLt; omega⟩).val := by
  apply propertyStep_of_idle_monitor_step
  · simpa only [jointFinish, jointStart, canonicalJoinState_system] using
      d.singletonExit_system_idle i zero
  · simpa only [jointFinish, jointStart, canonicalJoinState_monitor] using
      e.toTableauExecution.discreteStep i

/-- Strengthening the *existing* canonical goal with labelled singleton exits
preserves its language, for every signal and every choice of goal witness. -/
theorem canonicalReaches_iff_with_singleton_exits (σ : FiniteSignal Var) :
    T.CanonicalReaches H h σ ↔
      ∃ (e : T.CanonicalExecution h σ.horizon σ)
        (d : CanonicalSynchronization H h σ.horizon e), d.goalAtEnd ∧
        ∀ (i : Fin (e.n - 1)), e.duration ⟨i.val, by have := i.isLt; omega⟩ = 0 →
          T.canonicalProductPropertyStep H h σ.horizon
            (d.jointFinish ⟨i.val, by have := i.isLt; omega⟩
              (e.toTableauExecution.internal_finish_before i)).val
            (d.jointStart ⟨i.val + 1, by have := i.isLt; omega⟩).val := by
  constructor
  · rintro ⟨e, d, goal⟩
    exact ⟨e, d, goal, d.singletonExit_propertyStep⟩
  · rintro ⟨e, d, goal, _⟩
    exact ⟨e, d, goal⟩

/-- The system label on the singleton exit is absent. The equality with the
observed coordinates is a conclusion of the jump and the Section 2 signal law. -/
theorem singletonExit_observes_positive_flow_entry
    {aug : FiniteSignal T.CanonicalCompositionVar} (e : (B).PrelimExecution aug)
    (i : Fin e.count) (w : (B).State)
    (exitStep : T.canonicalProductPropertyStep H h τ w.val (e.start i).val)
    (t : aug.Time) (time : t.val = e.boundary i.castSucc) (x : Var) :
    w.val.2 (T.canonicalSystemCoordinate x) = aug.value t (T.canonicalSystemCoordinate x) := by
  obtain ⟨edge, _, _, idle, jump⟩ := exitStep
  have kept := jump.1
  rw [idle] at kept
  have same := congrFun (congrArg Prod.snd kept) x
  have upper := e.increasing (Fin.castSucc_lt_succ (i := i))
  have obs := e.signal_eq i t ⟨time.ge, time ▸ upper⟩
  have atZero : aug.value t = (e.start i).val.2 := by
    refine obs.trans ((Eq.trans (congrArg (e.curve i) ?_) (e.continuousStep i).2.1))
    apply Subtype.ext
    change t.val - e.boundary i.castSucc = 0
    rw [time, sub_self]
  rw [atZero]
  exact same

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
  for n in #[``CanonicalSynchronization.singletonExit_propertyStep,
      ``singletonExit_observes_positive_flow_entry,
      ``canonicalReaches_iff_with_singleton_exits,
      ``CanonicalSynchronization.right_system_flow_at_visit,
      ``final_singleton_of_right_system_flow] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} uses unexpected axiom {ax}"
end STLTableau.Section4.Tableau
