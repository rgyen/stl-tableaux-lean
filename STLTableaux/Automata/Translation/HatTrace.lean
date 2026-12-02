/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Automata.Composition.HatObservedPath

namespace STLTableau.Section4.Tableau
open Section3 HybridAutomaton
variable {Clock Var State : Type*} {T : Tableau Clock Var State}
variable {h : T.TranslationReady} {τ : ℝ} {σ : FiniteSignal Var}
local notation "A" => T.hatAutomaton h τ

private theorem jump_data {a b : (A).State} (j : (A).DiscreteStep a b) :
    ∃ l, T.HatEdge (a.val.1, l, b.val.1) ∧ T.HatTiming τ (a.val.1, l, b.val.1) a.val.2 ∧
      T.HatUpdate l a.val.2 b.val.2 ∧ b.val.2 T.hatDwell = 0 ∧ hatTime b = hatTime a ∧
      (a.val.2 T.hatDwell = 0 → ∀ x : T.realVariables,
        T.hatOld b.val.2 (.inl x) = T.hatOld a.val.2 (.inl x)) := by
  obtain ⟨k, src, dst, _, _, guard, update, zero, time, shared⟩ := j
  have eq : k.val = (a.val.1, k.val.2.1, b.val.1) := Prod.ext src (Prod.ext rfl dst)
  exact ⟨_, eq ▸ k.property, eq ▸ guard, update, zero, time, shared⟩

private theorem goal_positive {a b : (A).State} (j : (A).DiscreteStep a b)
    (goal : b.val.1 = T.hatGoal) : 0 < a.val.2 T.hatDwell := by
  obtain ⟨l, edge, timing, _⟩ := jump_data j
  rw [goal] at edge timing
  cases mode : a.val.1 with
  | inl p =>
    obtain ⟨q, m⟩ := p
    rw [mode] at edge timing
    cases m <;> cases l <;> simp_all [HatEdge, HatTiming, hatGoal]
  | inr m =>
    rw [mode] at edge timing
    cases m <;> cases l <;> simp_all [HatEdge, HatTiming, hatGoal]

private theorem block_zero_eq {a b : (A).State} (f : HatBlock σ a b) (hz : f.duration = 0) :
    a = b := by
  apply Subtype.ext
  refine Prod.ext f.step.1 (f.step.2.1.symm.trans (?_ : _ = _))
  have z : (⟨0, by simp⟩ : Set.Icc (0 : ℝ) f.duration) = ⟨f.duration, by simp⟩ :=
    Subtype.ext (by simp [hz])
  exact (congrArg f.curve z).trans f.step.2.2.1

/-- Includes a final singleton entering the waiting mode and a singleton at time zero. -/
theorem HatSegments.entry {a : (A).State} (p : HatSegments σ a)
    (live : a.val.1 ≠ T.hatGoal) (reset : a.val.2 T.hatDwell = 0)
    (z : σ.Time) (now : hatTime a = z.val) :
    ∀ x : T.realVariables, σ.value z x.val = T.hatOld a.val.2 (.inl x) := by
  induction p with
  | goal done => exact False.elim (live done)
  | @cons a b c f j _ ih =>
    by_cases zero : f.duration = 0
    · obtain rfl := block_zero_eq f zero
      obtain ⟨_, _, _, _, reset', time, shared⟩ := jump_data j
      have next : c.val.1 ≠ T.hatGoal := fun goal =>
        (ne_of_gt (goal_positive j goal)) reset
      exact fun x => (ih next reset' (time.trans now) x).trans (shared reset x)
    · intro x
      have pos : 0 < (f.duration : ℝ) :=
        lt_of_le_of_ne f.duration.coe_nonneg (fun eq => zero (Subtype.ext eq.symm))
      exact (f.observe ⟨0, by simp⟩ z pos ((add_zero _).trans now) x).trans
        (congrFun f.step.2.1 _)

structure HatVisit (σ : FiniteSignal Var) (h : T.TranslationReady) (τ : ℝ) where
  start : (T.hatAutomaton h τ).State
  finish : (T.hatAutomaton h τ).State
  q : T.states
  closed : Bool
  mode : start.val.1 = T.hatObserve q closed
  reset : start.val.2 T.hatDwell = 0
  before : hatTime start < τ
  block : HatBlock σ start finish
  entry : ∀ z : σ.Time, hatTime start = z.val →
    ∀ x : T.realVariables, σ.value z x.val = T.hatOld start.val.2 (.inl x)

namespace HatVisit
variable (v w : HatVisit σ h τ)

theorem finishMode : v.finish.val.1 = T.hatObserve v.q v.closed :=
  v.block.step.1.symm.trans v.mode

theorem residence : v.finish.val.2 T.hatDwell = v.block.duration :=
  (v.block.clock (.inr true)).trans (by
    change v.start.val.2 T.hatDwell + _ = _
    rw [v.reset, zero_add])

def Link : Prop :=
  ∃ l : EdgeLabel Clock, (v.q.val, l, w.q.val) ∈ T.edges ∧
    T.HatUpdate (.next l) v.finish.val.2 w.start.val.2 ∧
    hatTime w.start = hatTime v.finish ∧
    ((0 < v.block.duration ∧ w.closed = true) ∨
      (v.block.duration = 0 ∧ v.closed = true ∧ w.closed = false))

def Final : Prop := (v.block.duration = 0 → v.closed = true) ∧ (v.q ∈ T.goalModes ∨
  ∃ (l : EdgeLabel Clock) (q : T.states), hatTime v.finish = τ ∧
    (v.q.val, l, q.val) ∈ T.edges ∧ T.guardsHold l (T.hatOld v.finish.val.2) ∧ T.EndGoal q)
end HatVisit

/-- A nonempty list indexed by its number of links. -/
structure HatTrace (σ : FiniteSignal Var) (h : T.TranslationReady) (τ : ℝ) where
  links : ℕ
  visit : Fin (links + 1) → HatVisit σ h τ
  link : ∀ i : Fin links, (visit i.castSucc).Link (visit i.succ)
  final : (visit (Fin.last links)).Final

namespace HatTrace
variable {v : HatVisit σ h τ}

def single (v : HatVisit σ h τ) (final : v.Final) : HatTrace σ h τ :=
  ⟨0, fun _ => v, Fin.elim0, final⟩

def prepend (w : HatTrace σ h τ) (v : HatVisit σ h τ) (link : v.Link (w.visit 0)) :
    HatTrace σ h τ where
  links := w.links + 1
  visit := Fin.cases v w.visit
  link := by
    intro i
    cases i using Fin.cases with
    | zero => exact link
    | succ j => exact w.link j
  final := by
    change (Fin.cases (motive := fun _ => HatVisit σ h τ) v w.visit (Fin.last w.links).succ).Final
    simpa only [Fin.cases_succ] using w.final

end HatTrace

theorem trace_of_segments {a : (A).State} (p : HatSegments σ a) (q : T.states) (m : Bool)
    (mode : a.val.1 = T.hatObserve q m) (reset : a.val.2 T.hatDwell = 0)
    (before : hatTime a < τ) :
    ∃ tr : HatTrace σ h τ, (tr.visit 0).start = a ∧ (tr.visit 0).q = q ∧
      (tr.visit 0).closed = m := by
  induction p generalizing q m with
  | goal done => simp [mode, hatObserve, hatGoal] at done
  | @cons a b c f jump tail ih =>
    let v : HatVisit σ h τ := ⟨a, b, q, m, mode, reset, before, f,
      (HatSegments.cons f jump tail).entry (by simp [mode, hatObserve, hatGoal]) reset⟩
    have src : b.val.1 = T.hatObserve q m := v.finishMode
    obtain ⟨l, edge, timing, update, reset', time, _⟩ := jump_data jump
    rw [src] at edge timing
    cases dst : c.val.1 with
    | inl pair =>
      obtain ⟨q', m'⟩ := pair
      rw [dst] at edge timing
      cases l with
      | next label =>
        obtain ⟨w, eq, wq, wm⟩ := ih q' m' dst reset' (time.trans_lt timing.1)
        have connect : v.Link (w.visit 0) := by
          refine ⟨label, wq.symm ▸ edge, eq.symm ▸ update, eq.symm ▸ time, ?_⟩
          have dwell : b.val.2 T.hatDwell = (v.block.duration : ℝ) := v.residence
          rcases timing.2 with ⟨pos, mark⟩ | ⟨zero, mark, next⟩
          · exact Or.inl ⟨show (0 : ℝ) < v.block.duration from pos.trans_eq dwell, wm.trans mark⟩
          · exact Or.inr ⟨Subtype.ext (dwell.symm.trans zero), mark, wm.trans next⟩
        exact ⟨w.prepend v connect, rfl, rfl, rfl⟩
      | accept | commit | atEnd => cases m <;> contradiction
    | inr flag =>
      rw [dst] at edge timing
      have final : v.Final := by
        have positive (pos : 0 < b.val.2 T.hatDwell) (zero : v.block.duration = 0) : False := by
          have dwell : b.val.2 T.hatDwell = (v.block.duration : ℝ) := v.residence
          simp only [zero, NNReal.coe_zero] at dwell
          exact (ne_of_gt pos) dwell
        cases flag <;> cases l with
        | next => contradiction
        | commit => cases m <;> first | contradiction | exact ⟨fun _ => rfl, Or.inl edge⟩
        | accept => first | contradiction | exact ⟨fun hz => (positive timing hz).elim, Or.inl edge⟩
        | atEnd label q' =>
          first | contradiction | exact ⟨fun hz => (positive timing.2 hz).elim,
            Or.inr ⟨label, q', timing.1, edge.1, update.1, edge.2⟩⟩
      exact ⟨HatTrace.single v final, rfl, rfl, rfl⟩

end STLTableau.Section4.Tableau
