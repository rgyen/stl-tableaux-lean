import STLTableauxTest.Regression.SynchronizationPrefixAudit
import STLTableauxArchive.ModelChecking.ModelCheckingForward
import STLTableauxArchive.Automata.Translation.PrelimStateGoalForward

namespace SynchronizationPrefixAudit
open STLTableau STLTableau.Section4 STLTableau.Section4.Finiteness

def X : Set Unit := Set.univ
noncomputable abbrev U := withEmptyContinuation (Clock := Nat) X root

theorem ready : U.TranslationReady :=
  withEmptyContinuation_ready X root
    (finiteRootTableau_translationReady X (Set.toFinite _) root.val (fun _ _ => trivial))

/-- Both individual components really have the required witnesses. -/
theorem monitor_goal_exists :
    ∃ aug, U.TypedProjectsTo aug σ ∧
      (U.prelimAutomaton ready σ.horizon).PrelimReachesState aug
        (U.prelimGoal ready σ.horizon) := by
  have recognized : U.recognizes JudgementTableau.labels_finite σ P :=
    (emptyContinuation_recognizes_iff X root σ P).mpr
      ((inputTableau_recognizes_iff X root σ P stable).mpr root_true)
  apply empty_prelim_stateGoal_forward X root ready σ signal_wellBehaved _ P recognized
  intro a sub
  exact atom_subformula sub ▸ rfl

/-- Set the real-valued system variables to zero and retain the horizon,
clocks, and endpoint marker. -/
noncomputable def zeroReals (aug : FiniteSignal U.CompositionVar) :
    FiniteSignal U.CompositionVar :=
  { aug with value := fun t x => match x.val with
    | .inl _ => 0
    | .inr _ => aug.value t x }

theorem no_composed_goal_for {Mode Label : Type*} (K : HybridAutomaton Mode Label Unit)
    (fixed : ∀ s ∈ K.invariant, s.2 () = 0) (aug : FiniteSignal U.CompositionVar) :
    ¬ (U.systemTableauAutomaton K ready aug.horizon).PrelimReachesState aug
      (U.systemTableauGoal K ready aug.horizon) := by
  rintro ⟨e, s, goal, visit⟩
  let e' : (U.systemTableauAutomaton K ready aug.horizon).PrelimExecution (zeroReals aug) :=
    { e with
      signal_eq := by
        intro i t ht
        let z : Set.Icc (0 : ℝ) (e.duration i) :=
          ⟨t.val - e.boundary ⟨i.val, by omega⟩, by
          constructor
          · linarith [ht.1]
          · linarith [ht.2, e.duration_eq i]⟩
        funext x
        have value := congrFun (e.signal_eq i t ht) x
        have realZero : e.curve i z (U.systemCoordinate ()) = 0 :=
          fixed _ ((e.continuousStep i).2.2.2 z).2.1
        change (match x.val with
          | .inl _ => 0
          | .inr _ => aug.value t x) = e.curve i z x
        cases name : x.val with
        | inl a =>
          cases a
          have same : x = U.systemCoordinate () := Subtype.ext name
          simpa only [name, same] using realZero.symm
        | inr a => simpa only [name] using value }
  have reached : (U.systemTableauAutomaton K ready (zeroReals aug).horizon).PrelimReachesState
      (zeroReals aug) (U.systemTableauGoal K ready (zeroReals aug).horizon) :=
    ⟨e', s, goal, visit⟩
  have truth := (finite_systemTableau_goal_formula X root K (Set.toFinite _)
    (fun _ _ => trivial) (zeroReals aug) reached).2
  obtain ⟨t, _, atomTrue⟩ :=
    (FiniteSignal.satisfies_eventually_iff _ I (.atom atom) _).mp truth
  change (0 : ℝ) - 1 ≥ 0 at atomTrue
  norm_num at atomTrue

theorem no_composed_goal (aug : FiniteSignal U.CompositionVar) :
    ¬ (U.systemTableauAutomaton H ready aug.horizon).PrelimReachesState aug
      (U.systemTableauGoal H ready aug.horizon) :=
  no_composed_goal_for H (fun _ fixed => fixed) aug

/-- Bounded zero-time extension cannot repair an unconstrained signal suffix.
It retains exactly the same system invariant and continuous dynamics. -/
theorem no_extended_composed_goal (n : ℕ) (aug : FiniteSignal U.CompositionVar) :
    ¬ HybridAutomaton.PrelimReachesState
      (U.systemTableauAutomaton (H.boundedZeroTimeExtension n) ready aug.horizon) aug
      (U.systemTableauGoal (H.boundedZeroTimeExtension n) ready aug.horizon) :=
  no_composed_goal_for (H.boundedZeroTimeExtension n) (fun _ fixed => fixed) aug

/-- A signal with finite variability and right-continuous atoms can be
observed on a system prefix and reach a goal in the translated automaton
without a corresponding goal in the composed automaton. -/
theorem prefix_synchronization_obstruction :
    H.IsPrelimPrefix σ ∧ SignalAtomRightContinuous σ root.val ∧ σ.HasFiniteVariability root.val ∧
      σ.Satisfies root.val ⟨0, le_rfl, σ.horizon_pos⟩ ∧
      (∃ aug, U.TypedProjectsTo aug σ ∧
        (U.prelimAutomaton ready σ.horizon).PrelimReachesState aug
          (U.prelimGoal ready σ.horizon)) ∧
      ¬ (∃ aug : FiniteSignal U.CompositionVar,
        U.systemSignal aug = σ ∧
        (U.systemTableauAutomaton H ready aug.horizon).PrelimReachesState aug
          (U.systemTableauGoal H ready aug.horizon)) := by
  refine ⟨system_prefix, signal_wellBehaved, finite_variability, root_true,
    monitor_goal_exists, ?_⟩
  rintro ⟨aug, _, goal⟩
  exact no_composed_goal aug goal

noncomputable def specification : Formula Unit := .neg root.val

theorem negated_specification_normalizes :
    (Formula.neg specification).normalizeForTableau = root.val := rfl

theorem specification_stable : σ.StablePartition specification P := by
  intro i ψ sub
  change Formula.IsSubformula ψ (.neg root.val) at sub
  cases sub with
  | refl =>
    intro u v hu hv
    exact not_congr (stable i root.val (.refl _) u v hu hv)
  | neg sub => exact stable i ψ sub

theorem specification_finite_variability : σ.HasFiniteVariability specification :=
  ⟨P, specification_stable⟩

theorem specification_violated : ¬ σ.Satisfies specification ⟨0, le_rfl, σ.horizon_pos⟩ :=
  fun assumption => assumption root_true

theorem specification_atoms_continuous (a : AtomicProposition Unit)
    (sub : Formula.IsSubformula (.atom a) specification) : Continuous a.function := by
  change Formula.IsSubformula (.atom a) (.neg root.val) at sub
  cases sub with
  | neg sub =>
    have same := atom_subformula sub
    subst a
    exact atomic_function_continuous

/-- Replacing full trajectory membership by PREFIX membership would make
the reverse implication false. This is a regression, not a manuscript counterexample. -/
theorem prefix_reverse_obstruction :
    (∀ aug : FiniteSignal U.CompositionVar,
      ¬ (U.systemTableauAutomaton H ready aug.horizon).PrelimReachesState aug
        (U.systemTableauGoal H ready aug.horizon)) ∧
      H.IsPrelimPrefix σ ∧ σ.HasFiniteVariability specification ∧
      ¬ σ.Satisfies specification ⟨0, le_rfl, σ.horizon_pos⟩ ∧
      (Formula.neg specification).normalizeForTableau = root.val :=
  ⟨no_composed_goal, system_prefix, specification_finite_variability,
    specification_violated, negated_specification_normalizes⟩

theorem bounded_prefix_reverse_obstruction (n : ℕ) :
    (∀ aug : FiniteSignal U.CompositionVar,
      ¬ HybridAutomaton.PrelimReachesState
        (U.systemTableauAutomaton (H.boundedZeroTimeExtension n) ready aug.horizon) aug
        (U.systemTableauGoal (H.boundedZeroTimeExtension n) ready aug.horizon)) ∧
      (H.boundedZeroTimeExtension n).IsPrelimPrefix σ ∧
      σ.HasFiniteVariability specification ∧
      ¬ σ.Satisfies specification ⟨0, le_rfl, σ.horizon_pos⟩ :=
  ⟨no_extended_composed_goal n, ⟨shortExecution.inZeroTimeExtension H n⟩,
    specification_finite_variability, specification_violated⟩

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``monitor_goal_exists, ``no_composed_goal_for, ``no_composed_goal,
      ``no_extended_composed_goal,
      ``prefix_synchronization_obstruction, ``negated_specification_normalizes,
      ``specification_finite_variability, ``specification_atoms_continuous,
      ``specification_violated, ``prefix_reverse_obstruction,
      ``bounded_prefix_reverse_obstruction] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do throwError "{name} uses unexpected axiom {ax}"

end SynchronizationPrefixAudit
