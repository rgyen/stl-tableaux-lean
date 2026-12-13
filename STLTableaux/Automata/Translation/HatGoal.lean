/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Automata.Translation.HatForward

namespace STLTableau.Section4.Tableau
open HybridAutomaton
variable {Clock Var State Mode Label : Type*} {T : Tableau Clock Var State}
variable {H : HybridAutomaton Mode Label Var} {h : T.TranslationReady} {τ : ℝ}
local notation "A" => T.hatAutomaton h τ
local notation "B" => T.hatProduct H h τ

private def auxState (flag : Bool) (v : T.HAVar → ℝ) (r : ℝ)
    (nonneg : 0 ≤ r) (bound : v T.globalClock ≤ τ) : (A).State :=
  ⟨(.inr flag, hatValue v r), nonneg, bound, trivial⟩

private theorem auxAccept {s : H.State} {m : (A).State} {same}
    (edge : T.HatEdge (m.val.1, .accept, T.hatGoal))
    (timing : T.HatTiming τ (m.val.1, .accept, T.hatGoal) m.val.2) :
    ∃ z : (B).State, (B).DiscreteStep (hatJoin s m same) z ∧ z.val.1.2 = T.hatGoal := by
  let n := auxState (h := h) true (T.hatOld m.val.2) 0 le_rfl m.property.2.1
  refine ⟨hatJoin s n same, hat_join_jump (Or.inl rfl) ?_, rfl⟩
  exact ⟨⟨(m.val.1, .accept, T.hatGoal), edge⟩, rfl, rfl, rfl, rfl, timing,
    rfl, rfl, rfl, fun _ _ => rfl⟩

private def waitValue (v : T.HAVar → ℝ) (w : Var → ℝ) (r : ℝ) : T.HAVar → ℝ
  | .inl x => w x.val
  | .inr c => v (.inr c) + r

/-- The confirmation suffix uses the right-hand system flow on the same execution. -/
private theorem confirm {σ : FiniteSignal Var} (f : ObservedFlow H σ)
    (v : T.HAVar → ℝ) (same : ∀ x : T.realVariables, f.start.val.2 x.val = v (.inl x))
    (atStart : v T.globalClock = f.beginTime)
    (before : f.beginTime < τ) :
    let m := auxState (h := h) false v 0 le_rfl (atStart.trans_le before.le)
    ∃ z : (B).State, Relation.ReflTransGen (B).FiniteStep (hatJoin f.start m same) z ∧
      z.val.1.2 = T.hatGoal := by
  intro m
  let r : NNReal := min f.duration ⟨(τ - f.beginTime) / 2, by linarith⟩
  have pos : 0 < r := lt_min f.positive (show (0 : ℝ) < (τ - f.beginTime) / 2 by linarith)
  have bound : r ≤ f.duration := min_le_left _ _
  have short : (r : ℝ) ≤ (τ - f.beginTime) / 2 :=
    show r ≤ (⟨(τ-f.beginTime)/2, by linarith⟩ : NNReal) from min_le_right _ _
  let fs := f.step.stateAt ⟨r, by simp [bound]⟩
  let γ := HybridFlow.prefixCurve f.curve r bound
  have sys : H.ContinuousStep f.start fs r γ := f.step.prefixStep r bound
  let w := waitValue v fs.val.2 r
  let n := auxState (h := h) false w r r.coe_nonneg (by
    change v T.globalClock + r ≤ τ
    linarith)
  let δ (u : Set.Icc (0 : ℝ) r) := hatValue (waitValue v (γ u) u.val) u.val
  have mon : (A).ContinuousStep m n r δ := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · funext x
      rcases x with (x | c) | u
      · exact (congrFun sys.2.1 x.val).trans (same x)
      · exact add_zero _
      · rfl
    · exact congrArg (fun g => hatValue (waitValue v g r) r) sys.2.2.1
    · intro u
      refine ⟨?_, u.property.1, ?_, trivial⟩
      · rintro (c | b)
        · rfl
        · cases b
          · rfl
          · exact (zero_add u.val).symm
      · change v T.globalClock + u.val ≤ τ
        linarith [u.property.2]
  have flow := hat_join_flow (a := same) (b := fun _ => rfl) sys mon (fun _ _ => rfl)
  obtain ⟨z, jump, goal⟩ := auxAccept (s := fs) (m := n) (same := fun _ => rfl) trivial pos
  exact ⟨z, (.single (Or.inr ⟨r, pos, _, flow⟩) : Relation.ReflTransGen (B).FiniteStep _ _).tail
    (Or.inl jump), goal⟩

namespace CanonicalSynchronization
variable {σ : FiniteSignal Var} {e : T.CanonicalExecution h τ σ}
variable (d : CanonicalSynchronization H h τ e)
variable (init : ∀ l (q : T.states), (l, q.val) ∈ T.initial → q ∉ T.terminalModes)

include d init in
theorem hatGoalPath (goal : e.goal) : T.HatReaches H h τ := by
  let i := e.last
  let s := d.sysFinish i
  let m := e.hatFinish init i
  have finish : ∃ z : (B).State,
      Relation.ReflTransGen (B).FiniteStep (d.hatFinish init i) z ∧ z.val.1.2 = T.hatGoal := by
    rcases goal with final | ⟨target, term⟩
    · by_cases zero : e.duration i = 0
      · have closed := e.hatClosed_of_zero i zero
        have time := (e.duration_zero_iff i).mp zero
        have before := e.starts_before_horizon i
        let v := (e.finish i).2
        have atStart : v T.globalClock = e.time i.castSucc := (e.finish_time i).trans time.symm
        let w := auxState (h := h) false v 0 le_rfl (atStart.trans_le before.le)
        have commit : (A).DiscreteStep m w := by
          have mode : m.val.1 = T.hatObserve (e.finish i).1 true := by
            change T.hatObserve _ (e.hatClosed i) = _
            rw [closed]
          refine ⟨⟨(T.hatObserve (e.finish i).1 true, .commit, T.hatWait), final⟩,
            mode.symm, rfl, mode, rfl, ⟨atStart.trans_lt before, ?_⟩, rfl, rfl, rfl,
            fun _ _ => rfl⟩
          change (e.duration i : ℝ) = 0
          exact_mod_cast zero
        have step := hat_join_jump (a := d.sysFinish_shared i) (b := d.sysFinish_shared i)
          (Or.inl (rfl : s = s)) commit
        let g := d.system.observedFlow (d.owner i)
        let f := g.sliceAt (e.time i.succ) g.endTime
          ⟨(d.bounds i).1.trans (e.monotone Fin.castSucc_lt_succ.le),
            time ▸ (d.bounds i).2.1, le_rfl⟩
        have fs : f.start = s := rfl
        have fb : f.beginTime = e.time i.succ := g.sliceAt_begin _ _ _
        obtain ⟨z, path, accepted⟩ := confirm (h := h) f v (d.sysFinish_shared i)
          ((e.finish_time i).trans fb.symm) (fb.trans_lt (time ▸ before))
        exact ⟨z, path.head (Or.inl step), accepted⟩
      · have pos := lt_of_le_of_ne ((show (0 : NNReal) ≤ e.duration i from bot_le)) (Ne.symm zero)
        obtain ⟨z, step, accepted⟩ := auxAccept (s := s) (m := m) (same := d.sysFinish_shared i)
          (show T.HatEdge (_, .accept, T.hatGoal) from final) pos
        exact ⟨z, .single (Or.inl step), accepted⟩
    · obtain ⟨l, edge, guard⟩ := HorizonJump.edge_data T h τ term
      let v := T.reset l.resets (e.finish i).2
      let n := auxState (h := h) true v 0 le_rfl (by
        change (e.finish i).2 T.globalClock ≤ τ
        exact term.at_horizon.le)
      have positive : 0 < (e.duration i : ℝ) := by
        rw [e.duration_eq]
        exact sub_pos.mpr ((e.starts_before_horizon i).trans_eq
          (term.at_horizon.symm.trans (e.finish_time i)))
      have step : (A).DiscreteStep m n := by
        refine ⟨⟨(m.val.1, .atEnd l target.1, T.hatGoal), edge, term.target⟩,
          rfl, rfl, rfl, rfl, ⟨term.at_horizon, positive⟩, ⟨guard, fun _ => rfl⟩,
          rfl, rfl, fun _ _ => rfl⟩
      exact ⟨_, .single (Or.inl (hat_join_jump (b := d.sysFinish_shared i)
        (Or.inl (rfl : s = s)) step)), rfl⟩
  obtain ⟨z, suffix, accepted⟩ := finish
  exact ⟨_, z, d.hatInitial init, (d.hatPrefix init i).trans suffix, accepted⟩

end CanonicalSynchronization
end STLTableau.Section4.Tableau
