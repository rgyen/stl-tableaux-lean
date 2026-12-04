/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableaux.Automata.Composition.CanonicalTableauComposition

namespace STLTableau.Section4.Tableau
open HybridAutomaton
variable {Clock Var State Mode Label : Type*} (T : Tableau Clock Var State)

local notation "A" => T.canonicalAutomaton
local notation "B" => T.canonicalProduct

def canonicalProductGoal (H : HybridAutomaton Mode Label Var) (h : T.TranslationReady)
    (τ : ℝ) : Set (B H h τ).State :=
  {s | s.val.1.2 ∈ T.goalModes}

variable {T} (H : HybridAutomaton Mode Label Var) (h : T.TranslationReady) (τ : ℝ)

namespace CanonicalSynchronization
variable {τ h H} {σ : FiniteSignal Var} {e : T.CanonicalExecution h τ σ}
variable (d : CanonicalSynchronization H h τ e)

noncomputable def jointFinish (i : Fin e.n) (_before : e.time i.succ < τ) : (B H h τ).State :=
  canonicalJoinState H h τ (d.sysFinish i) (e.toTableauExecution.finishState i)
    (d.sysFinish_shared i)

theorem jointJump (i : Fin (e.n-1)) :
    (B H h τ).DiscreteStep (d.jointFinish ⟨i.val, by have := i.isLt; omega⟩
      (e.toTableauExecution.internal_finish_before i))
      (d.jointStart ⟨i.val+1,by have := i.isLt; omega⟩) := by
  apply (H.parallelOn_discrete_iff (A h τ) T.canonicalSystemName T.canonicalMonitorName _ _).2
  let j : Fin e.n := ⟨i.val,by have := i.isLt; omega⟩
  let k : Fin e.n := ⟨i.val+1,by have := i.isLt; omega⟩
  have before : e.time j.succ < τ := e.toTableauExecution.internal_finish_before i
  obtain ⟨m,src,dst,step⟩ := e.toTableauExecution.discreteStep i
  have edge : m.val = ((e.finish j).1,m.val.2.1,(e.start k).val.1) :=
    Prod.ext src (Prod.ext rfl dst)
  change ∃ l₁ l₂, (l₁,l₂) ≠ (none,none) ∧
    H.IdleEdge (T.canonicalSystemState H h τ (d.jointFinish j before)).val.1 l₁
      (T.canonicalSystemState H h τ (d.jointStart k)).val.1 ∧
    (A h τ).IdleEdge (T.canonicalMonitorState H h τ (d.jointFinish j before)).val.1 l₂
      (T.canonicalMonitorState H h τ (d.jointStart k)).val.1 ∧
    H.IdleJump l₁ (T.canonicalSystemState H h τ (d.jointFinish j before)).val
      (T.canonicalSystemState H h τ (d.jointStart k)).val ∧
    (A h τ).IdleJump l₂ (T.canonicalMonitorState H h τ (d.jointFinish j before)).val
      (T.canonicalMonitorState H h τ (d.jointStart k)).val
  simp only [jointFinish,jointStart,canonicalJoinState_system,canonicalJoinState_monitor]
  have link : d.sysFinish j = d.sysStart k ∨ H.DiscreteStep (d.sysFinish j) (d.sysStart k) := d.sysLink i
  rcases link with idle | ⟨s,hs,ht,sjump⟩
  · refine ⟨none,some m.val.2.1,by simp,congrArg (fun s : H.State => s.val.1) idle,
      edge ▸ m.property,congrArg Subtype.val idle,⟨m,edge,step⟩⟩
  · have se : s.val = ((d.sysFinish j).val.1,s.val.2.1,(d.sysStart k).val.1) :=
      Prod.ext hs (Prod.ext rfl ht)
    exact ⟨some s.val.2.1,some m.val.2.1,by simp,se ▸ s.property,edge ▸ m.property,
      ⟨s,se,sjump⟩,⟨m,edge,step⟩⟩

theorem jointFlow (i : Fin e.n) (pos : 0 < (e.duration i : ℝ))
    (before : e.time i.succ < τ) :
    ∃ (γ : HybridFlow.Curve T.CanonicalCompositionVar (e.duration i)),
      (B H h τ).ContinuousStep (d.jointStart i) (d.jointFinish i before) (e.duration i) γ ∧
      ∀ (t : σ.Time) (u : Set.Icc (0 : ℝ) (e.duration i)),
        e.time i.castSucc + u.val = t.val → u.val < e.duration i →
        ∀ x, γ u (T.canonicalSystemCoordinate x) = σ.value t x := by
  obtain ⟨γ, sys, mon, obs⟩ := d.jointCurve i pos
  refine ⟨γ, ?_, obs⟩
  apply (H.parallelOn_continuous_iff (A h τ) T.canonicalSystemName T.canonicalMonitorName).2
  change H.ContinuousStep (T.canonicalSystemState H h τ (d.jointStart i))
      (T.canonicalSystemState H h τ (d.jointFinish i before)) _ _ ∧
    (A h τ).ContinuousStep (T.canonicalMonitorState H h τ (d.jointStart i))
      (T.canonicalMonitorState H h τ (d.jointFinish i before)) _ _
  simp only [jointStart, jointFinish, canonicalJoinState_system, canonicalJoinState_monitor]
  refine ⟨sys, ?_⟩
  have eq : (fun u x => γ u (rightVar T.canonicalSystemName T.canonicalMonitorName x)) =
      e.curve i := funext (fun u => funext (mon u))
  rw [eq]
  exact e.toTableauExecution.continuousStep i

/-- The last flow can end at the horizon even when there is no terminal jump. -/
theorem jointHorizonFlow (endTime : e.cut = τ) :
    ∃ γ : HybridFlow.Curve T.CanonicalCompositionVar (e.duration e.last),
      H.ContinuousStep (d.sysStart e.last) (d.sysFinish e.last) (e.duration e.last)
        (fun u => γ u ∘ T.canonicalSystemCoordinate) ∧
      T.CanonicalFlow h τ (e.start e.last).val (e.finish e.last) (e.duration e.last)
        (fun u => γ u ∘ T.canonicalMonitorCoordinate) := by
  have positive : 0 < (e.duration e.last : ℝ) := by
    rw [e.duration_eq,e.toTableauExecution.last_succ]
    change 0 < e.cut - e.time e.last.castSucc
    rw [endTime]
    exact sub_pos.mpr (e.starts_before_horizon e.last)
  obtain ⟨γ,system,monitor,_⟩ := d.jointCurve e.last positive
  refine ⟨γ,system,?_⟩
  have eq : (fun u => γ u ∘ T.canonicalMonitorCoordinate) = e.curve e.last :=
    funext fun u => funext (monitor u)
  rw [eq]
  exact e.flow e.last

/-- A zero-time visit is a single product state, including at an early goal. -/
theorem jointZero (i : Fin e.n) (zero : e.duration i = 0) (before : e.time i.succ < τ) :
    d.jointStart i = d.jointFinish i before := by
  have times := (e.duration_zero_iff i).1 zero
  have sys : d.sysStart i = d.sysFinish i := d.system.stateAtTime_congr _ _ rfl times
  have mon := e.toTableauExecution.start_eq_finish_of_zero i zero
  apply Subtype.ext
  change (((d.sysStart i).val.1,(e.start i).val.1),
      T.canonicalJoinValue (d.sysStart i).val.2 (e.start i).val.2) =
    (((d.sysFinish i).val.1,(e.finish i).1),
      T.canonicalJoinValue (d.sysFinish i).val.2 (e.finish i).2)
  rw [sys, ← mon]

end CanonicalSynchronization

run_elab do
  for name in #[``CanonicalSynchronization.jointJump,
      ``CanonicalSynchronization.jointFlow,
      ``CanonicalSynchronization.jointHorizonFlow,
      ``CanonicalSynchronization.jointZero] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"

end STLTableau.Section4.Tableau
