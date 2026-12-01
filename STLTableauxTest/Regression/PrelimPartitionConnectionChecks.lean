import STLTableaux.Automata.Recognition.PrelimBoundedPartition
import STLTableaux.Semantics.Partitions.SingletonBoundaryPartition

/-! Two system flows with a jump that resets the physical value from 1 to 2.
In the refinement `[0,1), {1}, (1,2)`, the singleton uses the post-jump
value and the first flow ends at the pre-jump value. -/
namespace PrelimPartitionConnectionChecks
open STLTableau STLTableau.HybridAutomaton

def H : HybridAutomaton Bool Unit Unit where
  modes_finite := inferInstance
  variables_finite := inferInstance
  edge := {(false, (), true)}
  initial := {s | s.1 = false ∧ s.2 () = 0}
  invariant := Set.univ
  flow := fun s t v => ∀ x, v x = s.2 x + t
  trajectory_closed := HybridFlow.Closed.of_rebase_add _ _
    (by intro q v a b r s first total x
        dsimp only [Prod.snd] at *
        rw [total x, first x]; push_cast; ring)
    (by intro q v a b r s first second x
        dsimp only [Prod.snd] at *
        rw [second x, first x]; push_cast; ring)
  jump := fun _ a b => a.2 () = 1 ∧ b.2 () = 2
def state (m : Bool) (x : ℝ) : H.State := ⟨(m, fun _ => x), Set.mem_univ _⟩
theorem jump : H.DiscreteStep (state false 1) (state true 2) :=
  ⟨⟨(false, (), true), rfl⟩, rfl, rfl, rfl, rfl⟩
noncomputable def σ : FiniteSignal Unit :=
  ⟨2, by norm_num, fun t _ => if t.val < 1 then t.val else t.val + 1⟩
noncomputable def e : H.PrelimExecution σ where
  count := 2
  nonempty := by decide
  initialState := state false 0
  initial_mem := ⟨rfl, rfl⟩
  start := fun i => if i.val = 0 then state false 0 else state true 2
  finish := fun i => if i.val = 0 then state false 1 else state true 3
  boundary := fun i => i.val
  first_zero := by norm_num
  increasing := by
    intro i j hij
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast (show i.val < j.val from hij)
  last_le_horizon := by norm_num [σ]
  duration := fun _ => 1
  duration_eq := by intro i; fin_cases i <;> norm_num
  curve := fun i u _ => if i.val = 0 then u.val else 2 + u.val
  continuousStep := by
    intro i
    fin_cases i
    · refine ⟨rfl, rfl, rfl, ?_⟩
      intro u
      refine ⟨fun _ => ?_, Set.mem_univ _⟩
      change u.val = 0 + u.val
      ring
    · refine ⟨rfl, ?_, ?_, ?_⟩
      · funext x; norm_num [state]
      · funext x; norm_num [state]
      · intro u; exact ⟨fun _ => rfl, Set.mem_univ _⟩
  initialSteps := .refl
  discreteSteps := by
    intro i hi
    have h : i.val = 0 := by omega
    have index : i = ⟨0, by decide⟩ := Fin.ext h
    subst i
    exact .single jump
  signal_eq := by
    intro i t ht
    funext x
    fin_cases i
    · have h : t.val < 1 := by simpa using ht.2
      simp [σ, h]
    · have h : ¬ t.val < 1 := not_lt.mpr (by simpa using ht.1)
      simp [σ, h]
      ring
theorem full : e.ReachesHorizon := by
  unfold PrelimExecution.ReachesHorizon
  dsimp only [e]
  norm_num [σ]
def bs : Fin 4 → ℝ := ![0, 1, 1, 2]
def ms : Fin 4 → Marker := ![●, ●, ○, ●]
def R : IntervalPartition σ.domain :=
  IntervalPartition.ofSingletonBoundaries bs
    (by intro i j hij; change i.val ≤ j.val at hij
        fin_cases i <;> fin_cases j <;> norm_num [bs] at *)
    ms (by intro i hi; fin_cases i <;> norm_num [bs, ms] at *) rfl rfl

theorem fine : R.FinerThan (e.fullFlowPartition full) := by
  intro i
  fin_cases i
  · refine ⟨⟨0, by decide⟩, ?_⟩
    intro t ht
    simpa [R, IntervalPartition.ofSingletonBoundaries, IntervalPartition.markedBoundaryPiece,
      PrelimExecution.fullFlowPartition, IntervalPartition.ofBoundaries,
      MarkedInterval.mem_iff, bs, ms, e] using ht
  · refine ⟨⟨1, by decide⟩, ?_⟩
    intro t ht
    change (1 < t ∨ 1 = t ∧ True) ∧ (t < 1 ∨ t = 1 ∧ True) at ht
    simp only [PrelimExecution.fullFlowPartition, IntervalPartition.ofBoundaries,
      MarkedInterval.carrier_eq, Set.mem_Ico]
    dsimp only [e]
    norm_num only
    have equal : t = 1 := by
      rcases ht.1 with h | ⟨h, _⟩ <;>
        rcases ht.2 with h' | ⟨h', _⟩ <;> linarith
    subst t
    constructor <;> norm_num
  · refine ⟨⟨1, by decide⟩, ?_⟩
    intro t ht
    change (1 < t ∨ 1 = t ∧ False) ∧ (t < 2 ∨ t = 2 ∧ False) at ht
    simp only [PrelimExecution.fullFlowPartition, IntervalPartition.ofBoundaries,
      MarkedInterval.carrier_eq, Set.mem_Ico]
    dsimp only [e]
    norm_num only
    rcases ht.1 with lower | ⟨_, impossible⟩
    · refine ⟨lower.le, ?_⟩
      rcases ht.2 with upper | ⟨_, impossible⟩
      · exact upper
      · exact impossible.elim
    · exact impossible.elim

theorem singleton_next_idle :
    e.cellExitState full R fine ⟨1, by decide⟩ =
      e.cellEntryState full R fine ⟨2, by decide⟩ :=
  e.singleton_next_idle full R fine _ _ rfl (by change (1 : ℝ) - 1 = 0; ring)

theorem actual_connector : Relation.ReflTransGen H.DiscreteStep
    (e.cellExitState full R fine ⟨0, by decide⟩)
    (e.cellEntryState full R fine ⟨1, by decide⟩) :=
  e.cell_connector full R fine _ _ rfl

theorem singleton_observes_postjump :
    (e.cellEntryState full R fine ⟨1, by decide⟩).val.2 () = 2 := by
  rw [← e.cell_entry_signal full R fine]
  change (if (1 : ℝ) < 1 then 1 else 1 + 1) = 2
  norm_num

theorem signal_at_jump : σ.value ⟨1, by norm_num, by norm_num [σ]⟩ () = 2 := by
  dsimp only [σ]
  norm_num

theorem singleton_exit_is_entry :
    e.cellExitState full R fine ⟨1, by decide⟩ =
      e.cellEntryState full R fine ⟨1, by decide⟩ :=
  e.singleton_cell_state full R fine _ (by change (1 : ℝ) - 1 = 0; ring)

theorem first_owner : e.cellOwner full R fine ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  have bounds := e.cell_mem_bounds full R fine ⟨0, by decide⟩ (t := 0) (by
    exact ⟨Or.inr ⟨rfl, trivial⟩, Or.inl (by change (0 : ℝ) < 1; norm_num)⟩)
  have lower : ((e.cellOwner full R fine ⟨0, by decide⟩).val : ℝ) ≤ 0 := bounds.1
  apply Fin.ext
  exact_mod_cast le_antisymm lower (Nat.cast_nonneg _)

theorem first_exit_prejump :
    (e.cellExitState full R fine ⟨0, by decide⟩).val.2 () = 1 := by
  change (if (e.cellOwner full R fine ⟨0, by decide⟩).val = 0 then
    (R.interval ⟨0, by decide⟩).right - e.boundary (e.cellOwner full R fine ⟨0, by decide⟩).castSucc
    else 2 + ((R.interval ⟨0, by decide⟩).right -
      e.boundary (e.cellOwner full R fine ⟨0, by decide⟩).castSucc)) = 1
  rw [first_owner]
  dsimp only [R, IntervalPartition.ofSingletonBoundaries,
    IntervalPartition.markedBoundaryPiece, bs, e]
  norm_num

theorem boundary_values_differ :
    (e.cellExitState full R fine ⟨0, by decide⟩).val.2 () ≠
      (e.cellEntryState full R fine ⟨1, by decide⟩).val.2 () := by
  rw [first_exit_prejump, singleton_observes_postjump]
  norm_num

theorem bounded : ∀ (k : Fin e.count) (live : k.val + 1 < e.count),
    H.BoundedZeroTime 1 (e.finish k) (e.start ⟨k.val + 1, live⟩) := by
  intro k live
  have index : k = ⟨0, by decide⟩ := Fin.ext (by
    change k.val = 0
    change k.val + 1 < 2 at live
    omega)
  subst k
  exact H.boundedZeroTime_single (by decide) jump

theorem bounded_boundary_action : (H.boundedZeroTimeExtension 1).DiscreteStep
    (e.cellExitState full R fine ⟨0, by decide⟩)
    (e.cellEntryState full R fine ⟨1, by decide⟩) := by
  rcases e.cell_action_zeroTimeExtension full R fine 1 bounded
      ⟨0, by decide⟩ ⟨1, by decide⟩ rfl with idle | action
  · exact (boundary_values_differ (congrArg (fun s : H.State => s.val.2 ()) idle)).elim
  · exact action

theorem extended_positive_curve_unchanged :
    ((e.inZeroTimeExtension H 1).refinedObservedFlow full R fine ⟨0, by decide⟩
      (by change (0 : ℝ) < 1 - 0; norm_num)).curve =
      (e.refinedObservedFlow full R fine ⟨0, by decide⟩
        (by change (0 : ℝ) < 1 - 0; norm_num)).curve :=
  (e.refinedObservedFlow_inZeroTimeExtension full R fine 1 ⟨0, by decide⟩
    (by change (0 : ℝ) < 1 - 0; norm_num)).2.2

theorem refined_actual_observation (t : σ.Time)
    (u : Set.Icc (0 : ℝ) (e.refinedObservedFlow full R fine ⟨2, by decide⟩
      (by change (0 : ℝ) < 2 - 1; norm_num)).duration)
    (time : (R.interval ⟨2, by decide⟩).left + u.val = t.val)
    (before : u.val < (e.refinedObservedFlow full R fine ⟨2, by decide⟩
      (by change (0 : ℝ) < 2 - 1; norm_num)).duration) :
    (e.refinedObservedFlow full R fine ⟨2, by decide⟩
      (by change (0 : ℝ) < 2 - 1; norm_num)).curve u = σ.value t :=
  e.refinedObservedFlow_observe full R fine _ _ t u time before

run_elab do
  for name in #[``full, ``fine, ``singleton_next_idle, ``actual_connector,
      ``singleton_observes_postjump, ``first_exit_prejump, ``boundary_values_differ,
      ``signal_at_jump, ``singleton_exit_is_entry,
      ``bounded_boundary_action, ``extended_positive_curve_unchanged,
      ``refined_actual_observation] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"

end PrelimPartitionConnectionChecks
