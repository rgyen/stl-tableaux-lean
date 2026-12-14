/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Automata.Translation.PhysicalTranslationSupport
import STLTableaux.Automata.Translation.RawCanonicalSignalExtension

/-! Lemma 5.5 for the physical graph. The canonical automaton and the
induced partition use the same conventions as the symbolic graph. -/
namespace STLTableau.Section4.Compact.HA
open Section3 Finiteness

variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]
variable (X : Set Var) (root : Formula.NormalizedInput Var)
local notation "U" => graph (Clock := Clock) X root.val

private theorem canonical_visits_normalizedReady {τ : ℝ} {σ : FiniteSignal Var}
    (h : (U).TranslationReady) (e : (U).CanonicalExecution h τ σ)
    (i : Fin e.n) : (e.start i).val.1.val.form.NormalizedReady := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact graph_initial_normalizedReady X root e.initial_edge
  | succ k ih =>
    let j : Fin (e.n - 1) := ⟨k, by omega⟩
    let i : Fin e.n := ⟨k, by omega⟩
    have edge := (e.jump j).property.1
    change ((e.finish i).1.val, (e.jump j).val, (e.start ⟨k + 1, hk⟩).val.1.val) ∈
      (U).edges at edge
    rw [← (e.flow i).1] at edge
    exact graph_edge_normalizedReady X root.val edge (ih i.isLt)

private theorem canonical_recognizes_at_cut {τ : ℝ} {σ : FiniteSignal Var}
    (h : (U).TranslationReady) (e : (U).CanonicalExecution h τ σ)
    (goal : e.goal) (P : IntervalPartition σ.domain) (induced : e.Induces P) :
    (U).recognizes Generated.labels_finite σ P := by
  apply e.recognizes Generated.labels_finite (graph_trace_closed X root.val)
    ?_ ?_ induced goal
  · intro l q hi
    exact graph_initial_nonterminal X root.val (e := (l, q.val)) hi
  · intro i l hl
    exact (canonical_visits_normalizedReady X root h e i).1 l hl.1

/-- Every ordinary jump at τ enters a final mode with a terminal-position
label. The finite tableau has no edge out of this mode. -/
theorem horizon_step_is_last {τ : ℝ} (h : (U).TranslationReady)
    {a b : ((U).canonicalAutomaton h τ).State}
    (atEnd : a.val.2 (U).globalClock = τ)
    (step : ((U).canonicalAutomaton h τ).DiscreteStep a b) :
    (U).EndGoal b.val.1 ∧
      ∀ c, ¬ ((U).canonicalAutomaton h τ).DiscreteStep b c := by
  have goal := (((U).horizonJump_iff_discreteStep h τ a b).mpr ⟨atEnd, step⟩).target
  refine ⟨goal, ?_⟩
  rintro c ⟨e, source, _, _⟩
  have edge := e.property
  change (e.val.1.val, e.val.2.1, e.val.2.2.val) ∈ (U).edges at edge
  rw [source] at edge
  exact graph_no_final_edge X root.val goal.1 edge

/-- Lemma 5.5. The accepting run supplies an execution observing the signal
through its last visit, which may be a singleton. Conversely, each admissible
goal witness yields recognition for every partition it induces. -/
theorem canonical_translation_correctness (hX : X.Finite)
    (vars : ∀ x ∈ rootVariables root.val, x ∈ X)
    (nonStrict : ∀ a, Formula.IsSubformula (.atom a) root.val → a.relation = .ge)
    (σ : FiniteSignal Var) :
    let h := graph_translationReady (Clock := Clock) X root.val hX vars
    (SignalAtomRightContinuous σ root.val → ∀ P : IntervalPartition σ.domain,
      (U).recognizes Generated.labels_finite σ P →
        ∃ e : (U).TableauExecution h σ.horizon σ, e.goal) ∧
    (∀ (e : (U).CanonicalExecution h σ.horizon σ) (P : IntervalPartition σ.domain),
      e.GoalInduces P → (U).recognizes Generated.labels_finite σ P) ∧
    (∀ (e : (U).CanonicalExecution h σ.horizon σ), e.goal →
      ∃ P : IntervalPartition σ.domain, e.GoalInduces P ∧
        (U).recognizes Generated.labels_finite σ P) := by
  intro h
  refine ⟨?_, ?_, ?_⟩
  · intro well P recognized
    exact (U).forward_of_recognized h σ P root.val well Generated.labels_finite recognized
      (fun q a ha => let sub := graph_atom_subformula X root.val q a ha
        ⟨nonStrict a sub, sub⟩)
  · rintro e P ⟨goal, layout⟩
    exact canonical_recognizes_at_cut X root h e goal P layout
  · intro e goal
    obtain ⟨P, layout⟩ := e.exists_induces
    exact ⟨P, ⟨goal, layout⟩, canonical_recognizes_at_cut X root h e goal P layout⟩

/-- Lemma 5.5 stated with ordinary HA goal reachability. The finite path
follows the same observing visits. In reverse the supplied partition is
induced by the observing execution and its chosen cut. -/
theorem ordinary_translation_correctness (hX : X.Finite)
    (vars : ∀ x ∈ rootVariables root.val, x ∈ X)
    (nonStrict : ∀ a, Formula.IsSubformula (.atom a) root.val → a.relation = .ge)
    (σ : FiniteSignal Var) :
    let h := graph_translationReady (Clock := Clock) X root.val hX vars
    (SignalAtomRightContinuous σ root.val → ∀ P : IntervalPartition σ.domain,
      (U).recognizes Generated.labels_finite σ P →
        (∃ e : (U).TableauExecution h σ.horizon σ, e.reachesGoalAtCut) ∧
          ((U).canonicalAutomaton h σ.horizon).FiniteGoalReachable
            ((U).canonicalGoal h σ.horizon)) ∧
    (∀ (e : (U).CanonicalExecution h σ.horizon σ) (P : IntervalPartition σ.domain),
      e.toTableauExecution.reachesGoalAtCut → e.Induces P →
        (U).recognizes Generated.labels_finite σ P) := by
  have corr := canonical_translation_correctness (Clock := Clock) X root hX vars nonStrict σ
  constructor
  · intro well P accepted
    obtain ⟨e, goal⟩ := corr.1 well P accepted
    have reached := e.goal_iff_reachesGoalAtCut.mp goal
    exact ⟨⟨e, reached⟩, e.finiteGoalReachable reached⟩
  · intro e P reached layout
    exact corr.2.1 e P ⟨e.toTableauExecution.goal_iff_reachesGoalAtCut.mpr reached, layout⟩

end STLTableau.Section4.Compact.HA

namespace STLTableau.Section4.Compact.HA
open Section3 Finiteness Tableau
variable {Clock Var Mode Label : Type*} [DecidableEq Clock] [Infinite Clock]

/-- Every full system signal with the same completed accepting observation
satisfies the input. No existence of a continuation is inferred from a prefix. -/
theorem formula_on_every_full_signal_extension
    (X : Set Var) (root : Formula.NormalizedInput Var) (hX : X.Finite)
    (vars : ∀ x ∈ rootVariables root.val, x ∈ X)
    (nonStrict : ∀ a, Formula.IsSubformula (.atom a) root.val → a.relation = .ge)
    (H : HybridAutomaton Mode Label Var) (σ : FiniteSignal Var)
    (e : (graph (Clock := Clock) X root.val).CanonicalExecution
      (graph_translationReady X root.val hX vars) σ.horizon σ)
    (goal : e.goal) :
    ∀ η : FiniteSignal Var, η.horizon = σ.horizon →
      H.IsPrelimTrajectory η → e.toTableauExecution.SameObservedSignal η →
      H.IsPrelimTrajectory η ∧ η.Satisfies root.val ⟨0, le_rfl, η.horizon_pos⟩ := by
  intro η horizon full agree
  let d := e.reobserve η horizon agree
  have goalD : d.goal := (e.reobserve_goal η horizon agree).mpr goal
  have result := (canonical_translation_correctness (Clock := Clock) X root hX vars nonStrict η)
  have matchHorizon : η.horizon = σ.horizon := horizon
  let d' : (graph (Clock := Clock) X root.val).CanonicalExecution
      (graph_translationReady X root.val hX vars) η.horizon η :=
    d.castHorizon matchHorizon.symm
  have goalD' : d'.goal := (CanonicalExecution.cast_goal matchHorizon.symm d).mpr goalD
  obtain ⟨P, _, recognized⟩ := result.2.2 d' goalD'
  exact ⟨full, graph_sound X root.val η P recognized⟩

end STLTableau.Section4.Compact.HA
