/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Automata.Translation.HatTrace

namespace STLTableau.Section4.Tableau
open Section3 HybridAutomaton
variable {Clock Var State Mode Label : Type*} {T : Tableau Clock Var State}
variable {H : HybridAutomaton Mode Label Var} {h : T.TranslationReady} {τ : ℝ}
variable {σ : FiniteSignal Var}

namespace HatVisit
variable (v : HatVisit σ h τ)

theorem conditions : v.q ∉ T.terminalModes ∧
    (∀ m, Local.marker m ∈ T.label v.q.val → m = if v.closed then ● else ○) ∧
    (hatTime v.start < τ → ∀ a, Local.predicate (.plain (.atom a)) ∈ T.label v.q.val →
      T.atomHolds a (T.hatOld v.start.val.2)) := by
  have inv := v.start.property.2.2
  change (match v.start.val.1 with
    | .inl (q, closed) => _
    | .inr _ => True) at inv
  rw [v.mode] at inv
  exact inv

def oldStart : (T.canonicalAutomaton h τ).State :=
  ⟨(v.q, T.hatOld v.start.val.2), v.conditions.2.2 v.before, v.before.le⟩

/-- The hat monitor observes X strictly before τ. At its unobserved
endpoint, reuse the visit's entry values for X. The tableau clocks,
global time and every observed signal value are preserved. -/
noncomputable def oldValue (w : T.HatVar → ℝ) : T.HAVar → ℝ
  | .inl x => if T.hatOld w T.globalClock = τ then T.hatOld v.start.val.2 (.inl x)
              else T.hatOld w (.inl x)
  | .inr c => T.hatOld w (.inr c)

private theorem oldValue_before (w : T.HatVar → ℝ) (before : T.hatOld w T.globalClock < τ) :
    v.oldValue w = T.hatOld w := by
  funext z
  cases z <;> simp [oldValue, before.ne]

noncomputable def oldFinish := (v.q, v.oldValue v.finish.val.2)

theorem oldFlow : T.CanonicalFlow h τ v.oldStart.val v.oldFinish v.block.duration
    (fun u => v.oldValue (v.block.curve u)) := by
  refine ⟨rfl, (congrArg v.oldValue v.block.step.2.1).trans
    (v.oldValue_before _ v.before), congrArg v.oldValue v.block.step.2.2.1, ?_⟩
  intro u
  have flow := (v.block.step.2.2.2 u).1
  have inv := (v.block.step.2.2.2 u).2
  change T.HatInvariant τ (v.start.val.1, v.block.curve u) at inv
  rw [v.mode] at inv
  refine ⟨⟨fun c => flow (.inl c), flow (.inr false)⟩, ?_, inv.2.1⟩
  by_cases endTime : T.hatOld (v.block.curve u) T.globalClock = τ
  · intro a ha
    obtain ⟨args, holds⟩ := v.conditions.2.2 v.before a ha
    exact ⟨args, by simpa only [oldValue, if_pos endTime] using holds⟩
  · change (v.q, v.oldValue (v.block.curve u)) ∈ (T.baseAutomaton h).invariant
    rw [v.oldValue_before (v.block.curve u) (lt_of_le_of_ne inv.2.1 endTime)]
    exact inv.2.2.2.2 (lt_of_le_of_ne inv.2.1 endTime)

end HatVisit

namespace HatTrace
variable (tr : HatTrace σ h τ)

def time : Fin (tr.links + 1 + 1) → ℝ :=
  Fin.lastCases (hatTime (tr.visit (Fin.last _)).finish) (fun i => hatTime (tr.visit i).start)

@[simp] theorem beginTime (i : Fin (tr.links + 1)) :
    tr.time i.castSucc = hatTime (tr.visit i).start := Fin.lastCases_castSucc ..

theorem endTime (i : Fin (tr.links + 1)) : tr.time i.succ = hatTime (tr.visit i).finish := by
  induction i using Fin.lastCases with
  | last => exact Fin.lastCases_last ..
  | cast j =>
    obtain ⟨_, _, _, eq, _⟩ := tr.link j
    exact (tr.beginTime j.succ).trans eq

theorem duration_eq (i : Fin (tr.links + 1)) :
    ((tr.visit i).block.duration : ℝ) = tr.time i.succ - tr.time i.castSucc := by
  rw [tr.beginTime, tr.endTime, (tr.visit i).block.time]
  ring

theorem zero_iff (i : Fin (tr.links + 1)) :
    (tr.visit i).block.duration = 0 ↔ tr.time i.castSucc = tr.time i.succ := by
  have eq := tr.duration_eq i
  constructor
  · intro hz
    rw [hz, NNReal.coe_zero] at eq
    linarith
  · intro hz
    apply Subtype.ext
    change ((tr.visit i).block.duration : ℝ) = 0
    simpa only [hz, sub_self] using eq

theorem zero_closed (i : Fin (tr.links + 1)) (hz : (tr.visit i).block.duration = 0) :
    (tr.visit i).closed = true := by
  induction i using Fin.lastCases with
  | last => exact tr.final.1 hz
  | cast j =>
    obtain ⟨_, _, _, _, shape⟩ := tr.link j
    rcases shape with ⟨pos, _⟩ | ⟨_, closed, _⟩
    · exact ((ne_of_gt pos) hz).elim
    · exact closed

theorem isolated : IntervalPartition.IsolatedSingletons tr.time := by
  intro i live zero next
  let j : Fin tr.links := ⟨i.val, by omega⟩
  have z := (tr.zero_iff j.castSucc).mpr zero
  have n := tr.zero_closed j.succ ((tr.zero_iff j.succ).mpr next)
  obtain ⟨_, _, _, _, shape⟩ := tr.link j
  rcases shape with ⟨pos, _⟩ | ⟨_, _, openMark⟩
  · exact (ne_of_gt pos) z
  · simp [openMark] at n

theorem marker (first : (tr.visit 0).closed = true) (i : Fin (tr.links + 1)) :
    (if (tr.visit i).closed then ● else ○) =
      IntervalPartition.singletonMarkers tr.time i.castSucc := by
  induction i using Fin.cases with
  | zero =>
    rw [first]
    exact (IntervalPartition.singletonMarkers_first tr.time).symm
  | succ j =>
    change _ = IntervalPartition.singletonMarkers tr.time j.castSucc.succ
    have next : IntervalPartition.singletonMarkers tr.time j.castSucc.succ =
        (if tr.time j.castSucc.castSucc = tr.time j.castSucc.succ then ○ else ●) :=
      IntervalPartition.singletonMarkers_succ tr.time j.castSucc
    rw [next]
    obtain ⟨_, _, _, _, shape⟩ := tr.link j
    rcases shape with ⟨pos, closed⟩ | ⟨zero, _, openMark⟩
    · rw [if_neg (fun eq => (ne_of_gt pos) ((tr.zero_iff j.castSucc).mpr eq))]
      simp [closed]
    · rw [if_pos ((tr.zero_iff j.castSucc).mp zero)]
      simp [openMark]

/-- Forget the auxiliary modes and dwell coordinate on a path recovered from
ordinary reachability. The closing edge at the horizon is recorded separately. -/
noncomputable def execution (horizon : σ.horizon = τ) (first : (tr.visit 0).closed = true)
    (initial : (tr.visit 0).oldStart.val ∈ (T.baseAutomaton h).initial) :
    T.CanonicalExecution h τ σ := by
  classical
  let l := Classical.choose initial
  have data := Classical.choose_spec initial
  let val := Classical.choose data.2
  have hv := Classical.choose_spec data.2
  have zero : hatTime (tr.visit 0).start = 0 := congrFun hv.2 T.globalClock
  refine { n := tr.links + 1, nonempty := by omega, time := tr.time,
           first_zero := (tr.beginTime 0).trans zero,
           monotone := Fin.monotone_iff_le_succ.mpr (fun i => by
             linarith [tr.duration_eq i, (tr.visit i).block.duration.coe_nonneg]),
           isolated := tr.isolated,
           starts_before_horizon := fun i => (tr.beginTime i).trans_lt (tr.visit i).before,
           stop_le := ?_, horizon := horizon,
           start := fun i => (tr.visit i).oldStart, finish := fun i => (tr.visit i).oldFinish,
           initial := initial, initialLabel := l, initialValue := val, initial_edge := data.1,
           initial_guard := hv.1, initial_reset := hv.2,
           entry_observation := fun i z t =>
             (tr.visit i).entry z ((tr.beginTime i).symm.trans t.symm),
           duration := fun i => (tr.visit i).block.duration, duration_eq := tr.duration_eq,
           curve := fun i u => (tr.visit i).oldValue ((tr.visit i).block.curve u),
           flow := fun i => (tr.visit i).oldFlow,
           jump := ?_, observes := ?_, compatible := ?_ }
  · exact (Fin.lastCases_last ..).le.trans (tr.visit (Fin.last _)).finish.property.2.1
  · intro i
    let j : Fin tr.links := ⟨i.val, by have := i.isLt; omega⟩
    let label := Classical.choose (tr.link j)
    have link := Classical.choose_spec (tr.link j)
    exact ⟨label, link.1, link.2.1.1, link.2.1.2, link.2.2.1,
      (tr.visit j.succ).conditions.1⟩
  · intro i z bounds x
    let v := tr.visit i
    let u : Set.Icc (0 : ℝ) v.block.duration :=
      ⟨z.val - tr.time i.castSucc, by
        constructor <;> linarith [bounds.1, bounds.2, tr.duration_eq i]⟩
    have now : hatTime v.start + u.val = z.val := by
      dsimp [v, u]
      rw [tr.beginTime]
      ring
    have before : T.hatOld (v.block.curve u) T.globalClock < τ :=
      ((v.block.step.2.2.2 u).1 (.inr false)).trans_lt
        (now.trans_lt (z.property.2.trans_eq horizon))
    change σ.value z x.val = v.oldValue (v.block.curve u) (.inl x)
    rw [v.oldValue_before _ before]
    apply v.block.observe u z _ now x
    change z.val - tr.time i.castSucc < _
    linarith [bounds.2, tr.duration_eq i]
  · intro i m hm
    exact ((tr.visit i).conditions.2.1 m hm).trans (tr.marker first i)

theorem execution_goal (horizon first initial) :
    (tr.execution horizon first initial).goal := by
  rcases tr.final.2 with accepted | ⟨l, q, endTime, edge, guards, goal⟩
  · exact Or.inl accepted
  · exact Or.inr ⟨_, T.horizon_entry h τ _ endTime l q edge guards goal⟩
end HatTrace

/-- Soundness of the operational extraction for this particular path and every
system signal extending it. No canonical or admissible witness is an input. -/
theorem canonical_of_hat_path {a b : (T.hatProduct H h τ).State}
    (path : (T.hatProduct H h τ).PhysicalPath a b)
    (initial : a.val ∈ (T.hatProduct H h τ).initial) (goal : b.val.1.2 = T.hatGoal)
    (horizon : σ.horizon = τ)
    (observed : path.Follows (leftVar T.hatSystemName T.hatMonitorName) σ 0) :
    ∃ e : T.CanonicalExecution h τ σ, e.goal := by
  let m := H.rightStateOn (T.hatAutomaton h τ) T.hatSystemName T.hatMonitorName a
  obtain ⟨q, mode, reset, ini⟩ := initial.2
  obtain ⟨l, edge, val, guard, eq⟩ := ini
  have zero : hatTime m = 0 := congrFun eq T.globalClock
  have segments := segments_of_physical path goal (zero.symm ▸ observed)
  obtain ⟨tr, atStart, state, closed⟩ := trace_of_segments segments q true mode reset
    (zero.trans_lt (horizon ▸ σ.horizon_pos))
  have accepted : (tr.visit 0).oldStart.val ∈ (T.baseAutomaton h).initial := by
    refine ⟨l, ?_, val, guard, ?_⟩
    · change (l, (tr.visit 0).q.val) ∈ T.initial
      rw [state]
      exact edge
    exact (congrArg (fun z : (T.hatAutomaton h τ).State => T.hatOld z.val.2) atStart).trans eq
  exact ⟨tr.execution horizon closed accepted, tr.execution_goal horizon closed accepted⟩

end STLTableau.Section4.Tableau
