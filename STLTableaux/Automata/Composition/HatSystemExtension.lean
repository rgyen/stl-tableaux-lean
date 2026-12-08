/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Automata.Composition.HatObservedPath
import STLTableaux.Automata.Execution.BoundedZeroTimeExtension

namespace STLTableau.HybridAutomaton
variable {M L V M' L' V' Name : Type*} {H : HybridAutomaton M L V}

def PhysicalPath.elapsed {a b : H.State} : H.PhysicalPath a b → ℝ
  | .stop _ => 0
  | .jump _ tail => tail.elapsed
  | .flow (r := r) _ _ _ tail => r + tail.elapsed

/-- Fixed-horizon system extension on the observed coordinates of the same
finite run. No monitor occurs in this property. -/
def ExtendsToHorizon (H : HybridAutomaton M L V) (τ : ℝ) : Prop :=
  ∀ (a b : H.State), a.val ∈ H.initial → ∀ p : H.PhysicalPath a b, p.elapsed ≤ τ →
    ∃ σ : FiniteSignal V, σ.horizon = τ ∧ H.IsPrelimTrajectory σ ∧ p.Follows id σ 0

variable (K : HybridAutomaton M' L' V') (ι : V ↪ Name) (κ : V' ↪ Name)
local notation "P" => H.parallelOn K ι κ
local notation "left" => H.leftStateOn K ι κ

private theorem transport_source {a b c : H.State} (same : a = b) (q : H.PhysicalPath b c) :
    ∃ p : H.PhysicalPath a c, p.elapsed = q.elapsed ∧
      ∀ σ : FiniteSignal V, ∀ t, p.Follows id σ t ↔ q.Follows id σ t := by
  subst a
  exact ⟨q, rfl, fun _ _ => Iff.rfl⟩

theorem physical_project_left {a b : (P).State} (p : (P).PhysicalPath a b) :
    ∃ q : H.PhysicalPath (left a) (left b), q.elapsed = p.elapsed ∧
      ∀ σ : FiniteSignal V, ∀ t, q.Follows id σ t ↔ p.Follows (leftVar ι κ) σ t := by
  induction p with
  | stop a => exact ⟨.stop _, rfl, fun _ _ => Iff.rfl⟩
  | jump step _ ih =>
    obtain ⟨q, time, observes⟩ := ih
    rcases H.parallelOn_step_left K ι κ step with live | idle
    · exact ⟨.jump live q, time, observes⟩
    · obtain ⟨r, eq, obs⟩ := transport_source idle q
      exact ⟨r, eq.trans time, fun σ t => (obs σ t).trans (observes σ t)⟩
  | @flow a b c r pos γ step _ ih =>
    obtain ⟨q, time, observes⟩ := ih
    refine ⟨.flow pos (fun u x => γ u (leftVar ι κ x))
      (H.parallelOn_continuous_left K ι κ step) q, congrArg ((r : ℝ) + ·) time, ?_⟩
    exact fun σ t => and_congr_right (fun _ => observes σ (t + r))

private theorem prepend_discrete {a b c : H.State}
    (steps : Relation.ReflTransGen H.DiscreteStep a b) (q : H.PhysicalPath b c) :
    ∃ r : H.PhysicalPath a c, r.elapsed = q.elapsed ∧
      ∀ σ : FiniteSignal V, ∀ t, r.Follows id σ t ↔ q.Follows id σ t := by
  induction steps using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨q, rfl, fun _ _ => Iff.rfl⟩
  | head step _ ih =>
    obtain ⟨p, time, obs⟩ := ih
    exact ⟨.jump step p, time, obs⟩

private theorem unfold_normal_path (n : ℕ)
    {a b : (H.withInitialJumpClosure.boundedZeroTimeExtension n).State}
    (p : (H.withInitialJumpClosure.boundedZeroTimeExtension n).PhysicalPath a b) :
    ∃ q : H.PhysicalPath a b, q.elapsed = p.elapsed ∧
      ∀ σ : FiniteSignal V, ∀ t, q.Follows id σ t ↔ p.Follows id σ t := by
  induction p with
  | stop => exact ⟨.stop _, rfl, fun _ _ => Iff.rfl⟩
  | jump step _ ih =>
    obtain ⟨q, time, obs⟩ := ih
    have chain := (H.withInitialJumpClosure.extension_rtg_iff n).mp (.single step)
    obtain ⟨r, rt, ro⟩ := prepend_discrete (H := H) chain q
    exact ⟨r, rt.trans time, fun σ t => (ro σ t).trans (obs σ t)⟩
  | @flow a b c r pos γ step tail ih =>
    obtain ⟨q, time, obs⟩ := ih
    exact ⟨.flow pos γ step q, congrArg ((r : ℝ) + ·) time,
      fun σ t => and_congr_right (fun _ => obs σ (t + r))⟩

/-- The fixed-horizon assumption may be checked on the original system.
Expand the initial shortcut and every interior shortcut before extending. -/
theorem ExtendsToHorizon.normalized {τ : ℝ} (extend : H.ExtendsToHorizon τ) (n : ℕ) :
    (H.withInitialJumpClosure.boundedZeroTimeExtension n).ExtendsToHorizon τ := by
  intro a b init p bound
  obtain ⟨s, s', initial, eq, steps⟩ := init
  have same : s' = a := Subtype.ext eq
  obtain ⟨q, time, obs⟩ := unfold_normal_path (H := H) n p
  obtain ⟨r, rt, ro⟩ := prepend_discrete (same ▸ steps) q
  obtain ⟨σ, horizon, full, observed⟩ := extend s b initial r (rt.trans_le (time.trans_le bound))
  exact ⟨σ, horizon, (H.withInitialJumpClosure.boundedZeroTimeExtension_trajectory_iff n σ).mpr
    ((H.initialJumpClosure_trajectory_iff σ).mpr full), (obs σ 0).mp ((ro σ 0).mp observed)⟩

end STLTableau.HybridAutomaton

namespace STLTableau.Section4.Tableau
open HybridAutomaton
variable {Clock Var State Mode Label : Type*} {T : Tableau Clock Var State}
variable {H : HybridAutomaton Mode Label Var} {h : T.TranslationReady} {τ : ℝ}
local notation "A" => T.hatAutomaton h τ
local notation "B" => T.hatProduct H h τ
local notation "right" => H.rightStateOn A T.hatSystemName T.hatMonitorName

theorem hat_elapsed {a b : (B).State} (p : (B).PhysicalPath a b) :
    hatTime (right a) + p.elapsed = hatTime (right b) := by
  induction p with
  | stop => exact add_zero _
  | @jump a b c step _ ih =>
    rcases H.parallelOn_step_right A T.hatSystemName T.hatMonitorName step with live | idle
    · obtain ⟨_, _, _, j⟩ := live
      have time : hatTime (right b) = hatTime (right a) := j.2.2.2.2.2.1
      exact time ▸ ih
    · exact (congrArg (fun s => hatTime s + _) idle).trans ih
  | @flow a b c r pos γ step tail ih =>
    have f := H.parallelOn_continuous_right A T.hatSystemName T.hatMonitorName step
    have eq := ((f.2.2.2 ⟨r, by simp⟩).1 (.inr false))
    rw [f.2.2.1] at eq
    change hatTime (right b) = hatTime (right a) + r at eq
    change _ + ((r : ℝ) + tail.elapsed) = _
    linarith

/-- The path extension used for soundness follows from system-only extension.
Both hypotheses concern precisely the positive system curves in Section 2. -/
theorem hat_extends_of_system (extend : H.ExtendsToHorizon τ) : T.HatSystemExtends H h τ := by
  intro a b init _ p
  obtain ⟨q, elapsed, obs⟩ := physical_project_left A T.hatSystemName T.hatMonitorName p
  obtain ⟨_, _, _, _, _, _, _, eq⟩ := init.2
  have zero : hatTime (right a) = 0 := congrFun eq T.globalClock
  have time := hat_elapsed p
  rw [zero, zero_add] at time
  obtain ⟨σ, horizon, full, follows⟩ := extend _ _ init.1 q
    (elapsed.trans_le (time.trans_le (right b).property.2.1))
  exact ⟨σ, horizon, full, (obs σ 0).mp follows⟩

/-- Discharges the continuation premise of the two model checking theorems
using only a property of the original system. -/
theorem hat_extends_of_source_system (n : ℕ) (extend : H.ExtendsToHorizon τ) :
    T.HatSystemExtends (H.withInitialJumpClosure.boundedZeroTimeExtension n) h τ :=
  hat_extends_of_system (extend.normalized n)

end STLTableau.Section4.Tableau
