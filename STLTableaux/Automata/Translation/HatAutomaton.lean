/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Automata.Composition.CanonicalTableauComposition

/-! Operational monitor for standard reachability. The summands of the variable
type embed all Definition 5.3 coordinates and add one private residence clock.
The left boundary marker is finite control. -/
namespace STLTableau.Section4.Tableau
open Section3 HybridAutomaton
variable {Clock Var State Mode Label : Type*} (T : Tableau Clock Var State)

abbrev HatVar := T.HAVar ⊕ Unit
abbrev HatMode := (T.states × Bool) ⊕ Bool

def hatObserve (q : T.states) (closed : Bool) : T.HatMode := .inl (q, closed)
def hatWait : T.HatMode := .inr false
def hatGoal : T.HatMode := .inr true
def hatDwell : T.HatVar := .inr ()
def hatOld (v : T.HatVar → ℝ) : T.HAVar → ℝ := v ∘ Sum.inl

inductive HatAction (Clock Q : Type*)
  | next (label : EdgeLabel Clock)
  | atEnd (label : EdgeLabel Clock) (target : Q)
  | commit
  | accept

abbrev HatLabel := HatAction Clock T.states

def HatEdge : T.HatMode × T.HatLabel × T.HatMode → Prop
  | (.inl (p,_), .next l, .inl (q,_)) => (p.val,l,q.val) ∈ T.edges
  | (.inl (p,_), .atEnd l q, .inr true) => (p.val,l,q.val) ∈ T.edges ∧ T.EndGoal q
  | (.inl (p,true), .commit, .inr false) => p ∈ T.goalModes
  | (.inl (p,_), .accept, .inr true) => p ∈ T.goalModes
  | (.inr false, .accept, .inr true) => True
  | _ => False

def HatInvariant (τ : ℝ) (s : T.HatMode × (T.HatVar → ℝ)) : Prop :=
  0 ≤ s.2 T.hatDwell ∧ T.hatOld s.2 T.globalClock ≤ τ ∧
    match s.1 with
    | .inl (q,closed) =>
      q ∉ T.terminalModes ∧
      (∀ m, Local.marker m ∈ T.label q.val → m = if closed then ● else ○) ∧
      (T.hatOld s.2 T.globalClock < τ →
        ∀ a, Local.predicate (.plain (.atom a)) ∈ T.label q.val → T.atomHolds a (T.hatOld s.2))
    | .inr _ => True

def hatClock : T.clocks ⊕ Bool → T.HatVar
  | .inl c => .inl (.inr (.inl c))
  | .inr false => .inl T.globalClock
  | .inr true => T.hatDwell

def HatTiming (τ : ℝ) (e : T.HatMode × T.HatLabel × T.HatMode)
    (v : T.HatVar → ℝ) : Prop :=
  match e with
  | (.inl (_,a), .next _, .inl (_,b)) =>
    T.hatOld v T.globalClock < τ ∧
      ((0 < v T.hatDwell ∧ b = true) ∨ (v T.hatDwell = 0 ∧ a = true ∧ b = false))
  | (_, .atEnd .., _) => T.hatOld v T.globalClock = τ ∧ 0 < v T.hatDwell
  | (_, .commit, _) => T.hatOld v T.globalClock < τ ∧ v T.hatDwell = 0
  | (_, .accept, _) => 0 < v T.hatDwell
  | _ => False

def HatUpdate (l : T.HatLabel) (v w : T.HatVar → ℝ) : Prop :=
  match l with
  | .next a | .atEnd a _ =>
    T.guardsHold a (T.hatOld v) ∧ ∀ c : T.clocks, w (T.hatClock (.inl c)) =
      T.reset a.resets (T.hatOld v) (.inr (.inl c))
  | .accept | .commit => T.hatOld w = T.hatOld v

def hatAutomaton (h : T.TranslationReady) (τ : ℝ) :
    HybridAutomaton T.HatMode T.HatLabel T.HatVar where
  modes_finite := by
    letI := h.states_finite.to_subtype
    unfold HatMode
    infer_instance
  variables_finite := by
    letI := (T.baseAutomaton h).variables_finite
    unfold HatVar
    infer_instance
  edge := T.HatEdge
  initial := {s | ∃ q, s.1 = T.hatObserve q true ∧ s.2 T.hatDwell = 0 ∧
    (q,T.hatOld s.2) ∈ (T.baseAutomaton h).initial}
  invariant := T.HatInvariant τ
  flow := fun s r w => ∀ c, w (T.hatClock c) = s.2 (T.hatClock c) + r
  trajectory_closed := by
    apply HybridFlow.Closed.of_rebase_add
    · intro q v a b r s first total c
      change b _ = a _ + _
      rw [total c, first c]
      push_cast
      ring
    · intro q v a b r s first second c
      change b _ = v _ + _
      rw [second c]
      dsimp only [Prod.snd]
      rw [first c]
      push_cast
      ring
  jump := fun e s s' => s.1 = e.val.1 ∧ s'.1 = e.val.2.2 ∧
    T.HatTiming τ e.val s.2 ∧ T.HatUpdate e.val.2.1 s.2 s'.2 ∧
    s'.2 T.hatDwell = 0 ∧ T.hatOld s'.2 T.globalClock = T.hatOld s.2 T.globalClock ∧
    (s.2 T.hatDwell = 0 → ∀ x : T.realVariables, T.hatOld s'.2 (.inl x) = T.hatOld s.2 (.inl x))

abbrev HatName := T.CanonicalName ⊕ Unit

def hatSystemName : Var ↪ T.HatName :=
  T.canonicalSystemName.trans ⟨Sum.inl, Sum.inl_injective⟩

def hatMonitorName : T.HatVar ↪ T.HatName :=
  T.canonicalMonitorName.sumMap (Function.Embedding.refl Unit)

def hatProduct (H : HybridAutomaton Mode Label Var) (h : T.TranslationReady) (τ : ℝ) :=
  H.parallelOn (T.hatAutomaton h τ) T.hatSystemName T.hatMonitorName

theorem hat_shared_name (x : T.realVariables) :
    T.hatMonitorName (.inl (.inl x)) = T.hatSystemName x.val := rfl

theorem hat_dwell_private (x : Var) : T.hatMonitorName T.hatDwell ≠ T.hatSystemName x :=
  by intro eq; cases eq

end STLTableau.Section4.Tableau

namespace STLTableau.Section4.Tableau
variable {Clock Var State Mode Label : Type*} (T : Tableau Clock Var State)

def HatReaches (H : HybridAutomaton Mode Label Var) (h : T.TranslationReady) (τ : ℝ) : Prop :=
  (T.hatProduct H h τ).FiniteGoalReachable {s | s.val.1.2 = T.hatGoal}

end STLTableau.Section4.Tableau
