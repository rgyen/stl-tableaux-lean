import STLTableaux.Automata.Recognition.PrelimPartitionConnection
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

theorem signal_at_jump : σ.value ⟨1, by norm_num, by norm_num [σ]⟩ () = 2 := by
  dsimp only [σ]
  norm_num

theorem first_owner : e.cellOwner full R fine ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  have bounds := e.cell_mem_bounds full R fine ⟨0, by decide⟩ (t := 0) (by
    exact ⟨Or.inr ⟨rfl, trivial⟩, Or.inl (by change (0 : ℝ) < 1; norm_num)⟩)
  have lower : ((e.cellOwner full R fine ⟨0, by decide⟩).val : ℝ) ≤ 0 := bounds.1
  apply Fin.ext
  exact_mod_cast le_antisymm lower (Nat.cast_nonneg _)

/-- The first flow ends at the pre-jump value. The signal at the boundary
agrees with the start of the following flow. -/
example :
    (e.finish ⟨0, by decide⟩).val.2 () = 1 ∧
      σ.value ⟨1, by norm_num, by norm_num [σ]⟩ () =
        (e.start ⟨1, by decide⟩).val.2 () :=
  ⟨rfl, signal_at_jump⟩

run_elab do
  for name in #[``full,
      ``fine,
      ``signal_at_jump,
      ``first_owner] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"

end PrelimPartitionConnectionChecks
