import STLTableaux.Automata.Translation.CanonicalTableauExecution

/-! Definition 5.3 and Lemma 5.5. A horizon jump enters a final mode labelled
only by the closed marker. The jump uses the last flow endpoint. -/
namespace CanonicalGoalJumpChecks
open STLTableau STLTableau.Section3 STLTableau.Section4

def guard : Guard Unit := ⟨(), .ge, 1⟩
def sourceAtom : AtomicProposition Unit := ⟨1,fun _ => (),fun v => v 0,.ge⟩

def action : EdgeLabel Unit := ⟨{guard}, Set.finite_singleton _, ClockResetSet.empty⟩

def initialAction : EdgeLabel Unit := ⟨∅, Set.finite_empty, ClockResetSet.empty⟩

def T (m : Marker) : Tableau Unit Unit Bool where
  realVariables := Set.univ
  clocks := Set.univ
  states := Set.univ
  edges := {(false,action,true)}
  initial := {(initialAction,true)}
  final := {true}
  label := fun q => if q = true then {Local.marker m} else {Local.predicate (.plain (.atom sourceAtom))}
  label_atomic := by
    intro q l hl
    cases q
    · have eq : l = Local.predicate (.plain (.atom sourceAtom)) := by simpa using hl
      subst l
      trivial
    · have eq : l = Local.marker m := by simpa using hl
      subst l
      trivial

theorem ready (m : Marker) : (T m).TranslationReady where
  states_finite := Set.finite_univ
  variables_finite := Set.finite_univ
  clocks_finite := Set.finite_univ
  edge_states := fun _ _ => ⟨Set.mem_univ _,Set.mem_univ _⟩
  initial_states := fun _ _ => Set.mem_univ _
  final_states := Set.subset_univ _
  edge_guards := fun _ _ _ _ => Set.mem_univ _
  initial_guards := fun _ _ _ _ => Set.mem_univ _
  edge_resets := fun _ _ => Set.subset_univ _
  initial_resets := fun _ _ => Set.subset_univ _
  atom_variables := fun _ _ _ _ _ => Set.mem_univ _

abbrev A (m : Marker) := (T m).canonicalAutomaton (ready m) 1

def mode (m : Marker) (q : Bool) : (T m).states := ⟨q,Set.mem_univ _⟩

def endpointValue (m : Marker) (t c x : ℝ) : (T m).HAVar → ℝ
  | .inl _ => x
  | .inr (.inl _) => c
  | .inr (.inr _) => t

abbrev value (m : Marker) (t c : ℝ) := endpointValue m t c 7

private theorem atoms_hold (m : Marker) (q : Bool) (t c : ℝ) :
    (mode m q, value m t c) ∈ ((T m).baseAutomaton (ready m)).invariant := by
  intro a ha
  cases q
  · have eq : a = sourceAtom := by simpa [T,mode] using ha
    subst a
    exact ⟨fun _ => Set.mem_univ _,by change (0 : ℝ) ≤ 7; norm_num⟩
  · simp [T,mode] at ha

def state (m : Marker) (q : Bool) (t c : ℝ) (within : t < 1) : (A m).State :=
  ⟨(mode m q,value m t c), ⟨atoms_hold m q t c,fun _ => within⟩⟩

def edge (m : Marker) : {e // e ∈ (A m).edge} :=
  ⟨(mode m false,action,mode m true),rfl⟩

private theorem guards_hold (m : Marker) (t : ℝ) : (T m).guardsHold action (value m t 1) := by
  intro g hg
  change g = guard at hg
  subst g
  exact ⟨Set.mem_univ _,le_rfl⟩

private theorem end_closed : (T ●).EndGoal (mode ● true) := by
  refine ⟨rfl,?_⟩
  intro l hl
  exact Or.inr hl

theorem horizon_enters_goal_without_star :
    (T ●).HorizonJump (ready ●) 1 (mode ● false, value ● 1 1) (mode ● true, value ● 1 1) := by
  have unchanged : (T ●).reset action.resets (value ● 1 1) = value ● 1 1 := by
    funext x
    rcases x with x | (c | u) <;> rfl
  have step := (T ●).horizon_entry (ready ●) 1 (mode ● false, value ● 1 1)
    rfl action (mode ● true) rfl (guards_hold ● 1) end_closed
  change (T ●).HorizonJump (ready ●) 1 (mode ● false, value ● 1 1)
    (mode ● true, (T ●).reset action.resets (value ● 1 1)) at step
  rwa [unchanged] at step

theorem source_is_not_goal (t c : ℝ) (within : t < 1) :
    state ● false t c within ∉ (T ●).canonicalGoal (ready ●) 1 := by
  intro final
  change false = true at final
  cases final

theorem failing_guard_cannot_jump (b : (T ●).states × ((T ●).HAVar → ℝ)) :
    ¬ (T ●).HorizonJump (ready ●) 1 (mode ● false, value ● 1 0) b := by
  intro jump
  obtain ⟨l,edge,guards⟩ := Tableau.HorizonJump.edge_data (T ●) (ready ●) 1 jump
  have he : (false,l,b.1.val) = (false,action,true) := edge
  have eq : l = action := congrArg (fun z : Bool × EdgeLabel Unit × Bool => z.2.1) he
  rw [eq] at guards
  obtain ⟨_,impossible⟩ := guards guard rfl
  change (1 : ℝ) ≤ 0 at impossible
  norm_num at impossible

private theorem not_end_open (q : (T ○).states) : ¬ (T ○).EndGoal q := by
  intro h
  have target : q.val = true := h.1
  have label : Local.marker ○ ∈ (T ○).label q.val := by
    rw [target]
    rfl
  rcases h.2 _ label with bad | bad <;> cases bad

theorem open_final_entry_before_horizon :
    ∃ b : (A ○).State, (A ○).DiscreteStep (state ○ false 0 1 (by norm_num)) b ∧
      b ∈ (T ○).canonicalGoal (ready ○) 1 := by
  refine ⟨state ○ true 0 1 (by norm_num), ⟨edge ○,rfl,rfl,?_⟩,rfl⟩
  refine ⟨rfl,rfl,guards_hold ○ 0,fun _ => rfl,rfl,?_⟩
  intro terminal
  change Local.terminal ∈ ({Local.marker ○} : Set (Local Unit Unit)) at terminal
  cases terminal

theorem open_final_cannot_enter_at_horizon (b : (T ○).states × ((T ○).HAVar → ℝ)) :
    ¬ (T ○).HorizonJump (ready ○) 1 (mode ○ false, value ○ 1 1) b :=
  fun step => not_end_open b.1 step.target

theorem ordinary_mode_is_strict :
    (mode ● false, value ● 1 1) ∉ (A ●).invariant := by
  intro bound
  have nonterminal : mode ● false ∉ (T ●).terminalModes := by
    change Local.terminal ∉ ({Local.predicate (.plain (.atom sourceAtom))} : Set (Local Unit Unit))
    simp
  exact (lt_irrefl 1) (bound.2 nonterminal)

noncomputable def horizonCurve (u : Set.Icc (0 : ℝ) (1 : NNReal)) : (T ●).HAVar → ℝ :=
  endpointValue ● u.val u.val (if u.val < 1 then 7 else -1)

/-- The last flow may fail an atomic invariant at its unobserved endpoint. -/
theorem atomic_invariant_is_half_open_at_horizon :
    (T ●).CanonicalFlow (ready ●) 1 (mode ● false, value ● 0 0)
      (mode ● false, endpointValue ● 1 1 (-1)) 1 horizonCurve ∧
    ¬ (T ●).atomHolds sourceAtom (endpointValue ● 1 1 (-1)) := by
  constructor
  · refine ⟨rfl,?_,?_,?_⟩
    · simp [horizonCurve]
    · simp [horizonCurve]
    · intro u
      refine ⟨⟨fun _ => (zero_add u.val).symm, (zero_add u.val).symm⟩,?_⟩
      intro before
      have early : u.val < 1 := before.resolve_right (fun bad => bad rfl)
      rw [show horizonCurve u = value ● u.val u.val by simp [horizonCurve,early]]
      exact ⟨atoms_hold ● false u.val u.val,fun _ => early⟩
  · rintro ⟨_,test⟩
    change (0 : ℝ) ≤ -1 at test
    norm_num at test

private def singletonSignal : FiniteSignal Unit := ⟨1,by norm_num,fun t _ => 7 - t.val⟩

/-- The initial goal is a genuine witness with zero elapsed time. -/
theorem initial_goal_stops_at_singleton :
    ∃ e : (T ●).TableauExecution (ready ●) 1 singletonSignal,
      e.goal ∧ e.cut = 0 ∧ e.duration e.last = 0 := by
  let start := state ● true 0 0 (by norm_num)
  have guard : (T ●).guardsHold initialAction (value ● 0 0) := fun _ hg => (Set.notMem_empty _ hg).elim
  have reset : start.val.2 = (T ●).initialReset initialAction.resets (value ● 0 0) := by
    funext x
    rcases x with x | (c | u) <;> rfl
  let e : (T ●).TableauExecution (ready ●) 1 singletonSignal := {
    n := 1
    nonempty := by decide
    time := fun _ => 0
    first_zero := rfl
    monotone := fun _ _ _ => le_rfl
    isolated := by intro i hi; have := i.isLt; omega
    starts_before_horizon := fun _ => by norm_num
    stop_le := by norm_num
    horizon := rfl
    start := fun _ => start
    finish := fun _ => start.val
    initial := ⟨initialAction,rfl,_,guard,reset⟩
    initialLabel := initialAction
    initialValue := value ● 0 0
    initial_edge := rfl
    initial_guard := guard
    initial_reset := reset
    entry_observation := by
      intro i t ht x
      change (7 : ℝ) - t.val = 7
      change t.val = 0 at ht
      rw [ht,sub_zero]
    duration := fun _ => 0
    duration_eq := fun _ => by norm_num
    curve := fun _ _ => start.val.2
    flow := by
      intro i
      refine ⟨rfl,rfl,rfl,fun u => ⟨⟨fun _ => ?_,?_⟩,fun _ => start.property⟩⟩
      all_goals
        change (0 : ℝ) = 0 + u.val
        have eq : u.val = 0 := le_antisymm u.property.2 u.property.1
        rw [eq,add_zero]
    jump := fun i => i.elim0
    observes := by
      intro i t bound x
      exact (not_lt_of_ge t.property.1 bound.2).elim }
  exact ⟨e,Or.inl rfl,rfl,rfl⟩

run_elab do
  for decl in #[``horizon_enters_goal_without_star, ``source_is_not_goal, ``failing_guard_cannot_jump,
       ``open_final_entry_before_horizon, ``open_final_cannot_enter_at_horizon,
       ``ordinary_mode_is_strict, ``atomic_invariant_is_half_open_at_horizon,
      ``initial_goal_stops_at_singleton] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses unexpected axiom {ax}"

end CanonicalGoalJumpChecks
