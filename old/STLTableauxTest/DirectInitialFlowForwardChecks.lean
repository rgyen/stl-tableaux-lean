import STLTableauxTest.Regression.DirectInitialFlowChecks
import STLTableauxArchive.Automata.Execution.PrelimExecution
import STLTableauxArchive.Automata.Recognition.EmptyContinuationRecognition
import STLTableauxArchive.Automata.Translation.PrelimStateGoalCorrectness

namespace DirectInitialFlowChecks
open STLTableau STLTableau.HybridAutomaton
open STLTableau.Section4 STLTableau.Section4.Finiteness

theorem initial_equals_first_curve :
    σ.value ⟨0, le_rfl, σ.horizon_pos⟩ =
      direct.curve ⟨0, direct.nonempty⟩ ⟨0, by simp⟩ :=
  direct.signal_at_zero_curve

noncomputable def T := withEmptyContinuation (Clock := Nat) Set.univ root
theorem ready : (inputTableau (Clock := Nat) Set.univ root).TranslationReady :=
  finiteRootTableau_translationReady Set.univ Set.finite_univ root.val (by simp)

theorem recognized : T.recognizes JudgementTableau.labels_finite σ P := by
  apply (emptyContinuation_recognizes_iff (Clock := Nat) Set.univ root σ P).2
  apply (inputTableau_recognizes_iff Set.univ root σ P stable).2
  exact (p_iff_zero _).2 rfl

/-- In the actual finite graph, each valid closed early final singleton
can exit to the empty continuation with all shared real coordinates fixed.
This does not assert that arbitrary automaton jumps preserve real values. -/
theorem singleton_jump_preserves_real
    (a : (T.prelimAutomaton (withEmptyContinuation_ready _ _ ready) 1).State)
    (hf : a.val.1.val ∈ (inputTableau (Clock := Nat) Set.univ root).final)
    (hne : a.val.1.val ≠ emptyMode)
    (ht : a.val.2 (.inl T.globalClock) < 1) (closed : a.val.2 T.bit = 1) :
    ∃ b, (T.prelimAutomaton (withEmptyContinuation_ready _ _ ready) 1).DiscreteStep a b ∧
      b.val.1.val = emptyMode ∧
      ∀ x : T.realVariables, b.val.2 (.inl (.inl x)) = a.val.2 (.inl (.inl x)) := by
  let v : T.TypedVar → ℝ := fun x => match x with
    | .inl y => a.val.2 (.inl y)
    | .inr _ => 0
  let q : T.states := ⟨emptyMode, Or.inl rfl⟩
  have hem : T.label q.val = ∅ := empty_label Set.univ root
  have inv : (q, v) ∈ (T.prelimAutomaton (withEmptyContinuation_ready _ _ ready) 1).invariant := by
    refine ⟨Or.inl rfl, fun _ => ht.le, ?_, ?_⟩
    · intro p hp; rw [hem] at hp; exact hp.elim
    · intro m hm; rw [hem] at hm; exact hm.elim
  let b := (⟨(q, v), inv⟩ : (T.prelimAutomaton (withEmptyContinuation_ready _ _ ready) 1).State)
  refine ⟨b, ?_, rfl, fun _ => rfl⟩
  let edge := (a.val.1, emptyIncoming (Clock := Nat), q)
  have he : edge ∈ (T.prelimAutomaton (withEmptyContinuation_ready _ _ ready) 1).edge :=
    final_empty_edge Set.univ root _ hf hne
  refine ⟨⟨edge, he⟩, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl,
    ?_, fun _ => ⟨closed, rfl⟩, ?_⟩
  · intro g hg; exact hg.elim
  · intro c; rfl
  · change Section3.Local.terminal ∈ T.label q.val → _
    rw [hem]
    simp
  · intro _ p hp; exact a.property.2.2.1 p hp

/-- The full finite-tableau forward theorem is applied without supplying
an independent whole-signal right-continuity premise. -/
theorem actual_forward :
    ∃ aug, T.TypedProjectsTo aug σ ∧
      (T.prelimAutomaton (withEmptyContinuation_ready _ _ ready) 1).PrelimReachesState aug
        (T.prelimGoal (withEmptyContinuation_ready _ _ ready) 1) := by
  apply prelim_stateGoal_forward_of_continuousInitialFlow (Clock := Nat)
    Set.univ root Set.finite_univ (by simp) _ σ direct full starts_with_flow
    continuous_flows functions_continuous P recognized
  intro a sub
  cases sub
  rfl

run_elab do
  for name in #[``initial_equals_first_curve, ``recognized,
      ``singleton_jump_preserves_real, ``actual_forward] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"

end DirectInitialFlowChecks
