/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableauxTest.Regression.CanonicalProductObservationCounterexample
import STLTableauxArchive.Automata.Composition.CanonicalTableauComposition
import STLTableauxArchive.Automata.Composition.SharedParallelExecution
/-!
# Ordinary finite product reachability does not extract a canonical observation

The actual raw finite tableau for `(x ≥ 0 U -x ≥ 0) ∧ (true U x-1 ≥ 0)`
can reach a goal in an ordinary product prefix, although the projected full
system signal never satisfies `-x ≥ 0`. The monitor tests the pre-jump value
in a zero-duration visit; Section 2 observes the post-jump value instead.

The system starts with a positive flow, has no consecutive discrete steps,
and also supplies a longer full signal. This is a counterexample to the
finite reachability-to-observation bridge, not to full product trajectory
membership or the robust model-checking margin theorem.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
noncomputable section
namespace CanonicalProductObservationCounterexample
open STLTableau STLTableau.Section3 STLTableau.Section4 STLTableau.Section4.Finiteness
open HybridAutomaton
open CompletedDerivation

def mode0 : T.states := ⟨s0,s0_mem⟩
def mode1 : T.states := ⟨s1,s1_mem⟩
def mode2 : T.states := ⟨s2,s2_mem⟩
abbrev Monitor := T.canonicalAutomaton ready 2
abbrev Product := T.canonicalProduct Plant ready 2

def monitorValue (t x : ℝ) : T.HAVar → ℝ
  | .inl _ => x
  | .inr _ => t

private theorem atom0 (a : AtomicProposition Unit)
    (ha : Local.predicate (.plain (.atom a)) ∈ T.label s0) : a = leftAtom := by
  change Local.predicate (.plain (.atom a)) ∈ Generated.labels s0 at ha
  simpa [T,Generated.labels,s0,H0,CExpr.form,cont,Section3.TransitionForm.union,
    Section3.TransitionForm.ofState,Section3.TransitionForm.ofNextState,
    Section3.StateForm.union,Section3.StateForm.ofLocal,Section3.StateForm.empty,
    rootF,firstU,secondU,leftF,witnessF,laterF,Formula.untimedUntil,
    Section3.TransitionForm.KeepAtomic,Predicate.IsAtomic] using ha
private theorem atom1 (a : AtomicProposition Unit)
    (ha : Local.predicate (.plain (.atom a)) ∈ T.label s1) :
    a = leftAtom ∨ a = witnessAtom := by
  change Local.predicate (.plain (.atom a)) ∈ Generated.labels s1 at ha
  simpa [T,Generated.labels,s1,H1,CExpr.form,cont,term,Section3.TransitionForm.union,
    Section3.TransitionForm.ofState,Section3.TransitionForm.ofNextState,
    Section3.StateForm.union,Section3.StateForm.ofLocal,Section3.StateForm.empty,
    firstU,secondU,leftF,witnessF,laterF,Formula.untimedUntil,
    Section3.TransitionForm.KeepAtomic,Predicate.IsAtomic,or_comm] using ha
private theorem atom2 (a : AtomicProposition Unit)
    (ha : Local.predicate (.plain (.atom a)) ∈ T.label s2) : a = laterAtom := by
  change Local.predicate (.plain (.atom a)) ∈ Generated.labels s2 at ha
  simpa [T,Generated.labels,s2,H2,CExpr.form,term,Section3.TransitionForm.union,
    Section3.TransitionForm.ofState,Section3.StateForm.union,Section3.StateForm.ofLocal,
    secondU,laterF,Formula.untimedUntil,Section3.TransitionForm.KeepAtomic,Predicate.IsAtomic] using ha

def mon0 (t x : ℝ) (ct : t < 2) (hx : 0 ≤ x) : Monitor.State :=
  ⟨(mode0,monitorValue t x), ⟨by
    intro a ha
    have same := atom0 a ha
    subst a
    exact ⟨fun _ => Set.mem_univ _,hx⟩, ct.le⟩⟩
def mon1 (t : ℝ) (ct : t < 2) : Monitor.State :=
  ⟨(mode1,monitorValue t 0), ⟨by
    intro a ha
    rcases atom1 a ha with rfl | rfl
    · exact ⟨fun _ => Set.mem_univ _,le_rfl⟩
    · exact ⟨fun _ => Set.mem_univ _,by change (0:ℝ) ≤ -0; norm_num⟩, ct.le⟩⟩
def mon2 (t : ℝ) (ct : t < 2) : Monitor.State :=
  ⟨(mode2,monitorValue t 2), ⟨by
    intro a ha
    have same := atom2 a ha
    subst a
    exact ⟨fun _ => Set.mem_univ _,by change (0:ℝ) ≤ 2-1; norm_num⟩,ct.le⟩⟩

private theorem guards_empty (l : EdgeLabel Nat) (empty : l.guards = ∅) (v) :
    T.guardsHold l v := by intro g hg; rw [empty] at hg; cases hg

private theorem no_terminal (J : CExpr) : Local.terminal ∉ J.form.current.locals := by
  induction J with
  | pred _ => simp [CExpr.form,Section3.TransitionForm.ofState,Section3.StateForm.ofLocal]
  | next _ => simp [CExpr.form,Section3.TransitionForm.ofNextState,Section3.StateForm.empty]
  | conj J K hJ hK =>
    change Local.terminal ∉ J.form.current.locals ∪ K.form.current.locals
    intro ht
    exact ht.elim hJ hK

def monitorEdge01 : {e // e ∈ Monitor.edge} := ⟨(mode0,s1.incoming,mode1),edge01⟩
def monitorEdge12 : {e // e ∈ Monitor.edge} := ⟨(mode1,s2.incoming,mode2),edge12⟩

theorem jump01_raw : Monitor.jump monitorEdge01 (mon0 1 0 (by norm_num) le_rfl).val
    (mon1 1 (by norm_num)).val := by
  refine ⟨rfl,rfl,guards_empty _ H1.guards_empty _,?_,rfl,?_⟩
  · intro c
    rfl
  · exact Or.inl ⟨by change (1 : ℝ) < 2; norm_num, fun ht => no_terminal H1 ht.1⟩
theorem jump12_raw : Monitor.jump monitorEdge12 (mon1 1 (by norm_num)).val
    (mon2 1 (by norm_num)).val := by
  refine ⟨rfl,rfl,guards_empty _ H2.guards_empty _,?_,rfl,?_⟩
  · intro c
    rfl
  · exact Or.inl ⟨by change (1 : ℝ) < 2; norm_num, fun ht => no_terminal H2 ht.1⟩

def joined0 (t x : ℝ) (ct : t < 2) (hx : 0 ≤ x) : Product.State :=
  T.canonicalJoinState Plant ready 2 (plantPoint false x (fun _ => hx)) (mon0 t x ct hx)
    (by intro z; rfl)
def joined1 : Product.State :=
  T.canonicalJoinState Plant ready 2 plantBoundary (mon1 1 (by norm_num)) (by intro z; rfl)
def joined2 (t : ℝ) (ct : t < 2) : Product.State :=
  T.canonicalJoinState Plant ready 2 plantAfter (mon2 t ct) (by intro z; rfl)

theorem product_jump01 : Product.DiscreteStep
    (joined0 1 0 (by norm_num) le_rfl) joined1 := by
  apply (Plant.parallelOn_discrete_iff Monitor T.canonicalSystemName T.canonicalMonitorName _ _).2
  change ∃ l₁ l₂, _
  refine ⟨none,some s1.incoming,by simp,rfl,edge01,rfl,?_⟩
  exact ⟨monitorEdge01,rfl,jump01_raw⟩
theorem product_jump12 : Product.DiscreteStep joined1 (joined2 1 (by norm_num)) := by
  apply (Plant.parallelOn_discrete_iff Monitor T.canonicalSystemName T.canonicalMonitorName _ _).2
  change ∃ l₁ l₂, _
  refine ⟨some (),some s2.incoming,by simp,rfl,edge12,?_,?_⟩
  · exact ⟨⟨(false,(),true),rfl⟩,rfl,rfl,rfl⟩
  · exact ⟨monitorEdge12,rfl,jump12_raw⟩

def joinedValue (t x : ℝ) : T.CanonicalCompositionVar → ℝ :=
  T.canonicalJoinValue (fun _ => x) (monitorValue t x)

def curve0 (u : Set.Icc (0:ℝ) 1) := joinedValue u.val ((1-u.val)/2)
def curve2 (u : Set.Icc (0:ℝ) (1/2)) := joinedValue (1+u.val) 2

private theorem joined0_value (t x : ℝ) (ct hx) :
    (joined0 t x ct hx).val.2 = joinedValue t x := rfl
private theorem joined2_value (t : ℝ) (ct) :
    (joined2 t ct).val.2 = joinedValue t 2 := rfl

private theorem curve0_start : curve0 ⟨0,by simp⟩ =
    (joined0 0 (1/2) (by norm_num) (by norm_num)).val.2 := by
  change joinedValue 0 ((1-0)/2) = joinedValue 0 (1/2)
  norm_num
private theorem curve0_finish : curve0 ⟨1,by simp⟩ =
    (joined0 1 0 (by norm_num) le_rfl).val.2 := by
  change joinedValue 1 ((1-1)/2) = joinedValue 1 0
  norm_num
private theorem curve2_start : curve2 ⟨0,by simp⟩ = (joined2 1 (by norm_num)).val.2 := by
  change joinedValue (1+0) 2 = joinedValue 1 2
  norm_num
private theorem curve2_finish : curve2 ⟨1/2,by simp⟩ =
    (joined2 (3/2) (by norm_num)).val.2 := by
  change joinedValue (1+1/2) 2 = joinedValue (3/2) 2
  norm_num

theorem first_flow : Product.ContinuousStep
    (joined0 0 (1/2) (by norm_num) (by norm_num))
    (joined0 1 0 (by norm_num) le_rfl) 1 curve0 := by
  refine ⟨rfl,curve0_start,curve0_finish,?_⟩
  intro u
  constructor
  · change ((1-u.val)/2 = (1:ℝ)/2-u.val/2) ∧
      (∀ c : T.clocks, u.val = 0+u.val) ∧ u.val = 0+u.val
    exact ⟨by ring,by simp⟩
  · have ct : u.val < 2 := by
      have upper := u.property.2
      norm_num at upper
      linarith
    have hx : 0 ≤ (1-u.val)/2 := by
      have upper := u.property.2
      norm_num at upper
      linarith
    exact (joined0 u.val ((1-u.val)/2) ct hx).property

theorem second_flow : Product.ContinuousStep (joined2 1 (by norm_num))
    (joined2 (3/2) (by norm_num)) (1/2) curve2 := by
  refine ⟨rfl,curve2_start,curve2_finish,?_⟩
  intro u
  constructor
  · change (2:ℝ) = 2 ∧ (∀ c : T.clocks, 1+u.val = 1+u.val) ∧ 1+u.val = 1+u.val
    exact ⟨rfl,fun _ => rfl,rfl⟩
  · have ct : 1+u.val < 2 := by
      have upper := u.property.2
      norm_num at upper
      linarith
    exact (joined2 (1+u.val) ct).property

theorem product_initial : (joined0 0 (1/2) (by norm_num) (by norm_num)).val ∈
    Product.initial := by
  refine ⟨⟨rfl,rfl⟩,?_⟩
  refine ⟨s0.incoming,initial0,monitorValue 0 (1/2),guards_empty _ H0.guards_empty _,?_⟩
  have eq : (T.canonicalJoinValue (fun _ => (1:ℝ)/2) (monitorValue 0 (1/2)) ∘
      T.canonicalMonitorCoordinate) = monitorValue 0 (1/2) := by
    funext z
    exact T.canonicalJoinValue_monitor _ _ (by intro x; rfl) z
  change (T.canonicalJoinValue (fun _ => (1:ℝ)/2) (monitorValue 0 (1/2)) ∘
      T.canonicalMonitorCoordinate) = T.initialReset s0.incoming.resets (monitorValue 0 (1/2))
  rw [eq,show s0.incoming.resets = ClockResetSet.empty from H0.no_resets.1]
  funext z
  cases z with
  | inl x => rfl
  | inr c => cases c <;> rfl

def augmented : FiniteSignal T.CanonicalCompositionVar :=
  ⟨2,by norm_num,fun t => joinedValue t.val (observed.value t ())⟩

theorem source_projection : augmented.reindex T.canonicalSystemCoordinate = observed := by
  rfl

noncomputable def productExecution : Product.PrelimExecution augmented where
  count := 2
  nonempty := by decide
  initialState := joined0 0 (1/2) (by norm_num) (by norm_num)
  initial_mem := product_initial
  start := fun i => if i.val = 0 then joined0 0 (1/2) (by norm_num) (by norm_num)
    else joined2 1 (by norm_num)
  finish := fun i => if i.val = 0 then joined0 1 0 (by norm_num) le_rfl
    else joined2 (3/2) (by norm_num)
  boundary := ![0,1,3/2]
  first_zero := rfl
  increasing := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at *
  last_le_horizon := by norm_num [augmented]
  duration := fun i => if i.val = 0 then 1 else 1/2
  duration_eq := by intro i; fin_cases i <;> norm_num
  curve := fun i u => if i.val = 0 then joinedValue u.val ((1-u.val)/2)
    else joinedValue (1+u.val) 2
  continuousStep := by
    intro i
    fin_cases i
    · exact first_flow
    · exact second_flow
  initialSteps := .refl
  discreteSteps := by
    intro i hi
    change i.val+1 < 2 at hi
    have same : i = ⟨0,by decide⟩ := Fin.ext (by change i.val = 0; omega)
    subst i
    exact (Relation.TransGen.single product_jump01).tail product_jump12
  signal_eq := by
    intro i t ht
    fin_cases i
    · have upper : t.val < 1 := ht.2
      change joinedValue t.val (observed.value t ()) = joinedValue (t.val-0) ((1-(t.val-0))/2)
      simp [observed,signal,upper]
    · have lower : 1 ≤ t.val := ht.1
      change joinedValue t.val (observed.value t ()) = joinedValue (1+(t.val-1)) 2
      simp [observed,signal,not_lt_of_ge lower]

theorem ordinary_product_goal : Product.PrelimReachesState augmented
    (T.canonicalProductGoal Plant ready 2) := by
  refine ⟨productExecution,joined2 1 (by norm_num),?_,?_⟩
  · exact final2
  · refine Or.inl ⟨⟨1,by decide⟩,⟨0,by norm_num⟩,?_⟩
    change (joined2 1 _).val = ((joined2 1 _).val.1,joinedValue (1+0) 2)
    rw [add_zero]
    rfl

/-- The atom on the following open interval extends to the signal singleton.
The intermediate product visit reads a different valuation. -/
theorem next_atom_at_signal_singleton :
    let t : observed.Time := ⟨1, by constructor <;> norm_num [observed, signal]⟩
    laterAtom.Holds (observed.value t) ∧
      ¬ laterAtom.Holds (fun x => joined1.val.2 (T.canonicalSystemCoordinate x)) := by
  dsimp only
  constructor
  · apply atom_at_left_of_right_continuous observed laterAtom rfl _ 2 (by norm_num)
      (observed_atom_right_continuous laterAtom (.and_right (.until_right (.refl _))) _)
    intro u after _
    change (1 : ℝ) < u.val at after
    change 0 ≤ (if u.val < 1 then (1-u.val)/2 else 2) - 1
    rw [if_neg (not_lt_of_ge after.le)]
    norm_num
  · change ¬ (0 : ℝ) ≤ 0 - 1
    norm_num

/-- The unique system jump is already in normal form. At the ordinary
product boundary the intermediate valuation differs from the observed one,
despite right continuity of every input atom on the full system signal. -/
theorem normalized_right_continuous_singleton_mismatch :
    let t : observed.Time := ⟨1, by constructor <;> norm_num [observed, signal]⟩
    Plant.IsPrelimTrajectory observed ∧ SignalAtomRightContinuous observed rootF ∧
    (∀ a b c, ¬ (Plant.DiscreteStep a b ∧ Plant.DiscreteStep b c)) ∧
    productExecution.boundary ⟨1, by decide⟩ = t.val ∧
    Product.DiscreteStep (productExecution.finish ⟨0, by decide⟩) joined1 ∧
    Product.DiscreteStep joined1 (productExecution.start ⟨1, by decide⟩) ∧
    joined1.val.2 (T.canonicalSystemCoordinate ()) ≠ observed.value t () := by
  dsimp only
  refine ⟨actual_system_signal, observed_atom_right_continuous,
    plant_no_consecutive_zero_time_jumps, rfl, product_jump01, product_jump12, ?_⟩
  change (0 : ℝ) ≠ (if (1 : ℝ) < 1 then (1 - 1) / 2 else 2)
  norm_num

/-- A whole system signal and an ordinary product goal do not, by
 themselves, supply a completed accepting observation of that signal. -/
theorem ordinary_goal_without_completed_observation :
    Plant.IsPrelimTrajectory (augmented.reindex T.canonicalSystemCoordinate) ∧
    Product.PrelimReachesState augmented (T.canonicalProductGoal Plant ready 2) ∧
    ¬ ∃ e : T.CanonicalExecution ready 2 observed, e.goal :=
  ⟨source_projection.symm ▸ actual_system_signal,ordinary_product_goal,
    no_completed_accepting_observation⟩

run_elab do
  for name in #[``ordinary_product_goal,
      ``next_atom_at_signal_singleton,
      ``normalized_right_continuous_singleton_mismatch,
      ``ordinary_goal_without_completed_observation] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"

end CanonicalProductObservationCounterexample
