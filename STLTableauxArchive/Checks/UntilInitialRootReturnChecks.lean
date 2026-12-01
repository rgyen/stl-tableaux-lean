import STLTableauxTest.Regression.UntilInitialPathAdmissionChecks
import STLTableauxArchive.Automata.Translation.InitialRootReturn

namespace STLTableau.Section4.Finiteness.UntilAdmissionAudit.PrunedExecution
open Section3

/-- The destination of the first zero-time jump is already an admissible
initial state. Its original incoming label and reset witness are retained. -/
theorem middle_initial : s1.val ∈ H.initial := by
  apply T.initial_of_zero_time_jump ready 1 (by norm_num) step01 rfl
  intro l he
  exact ⟨finiteRootTableau_root_return_initial Set.univ root he.1 rfl,
    compat _ (Or.inr (Or.inl rfl))⟩

noncomputable def rebasedExecution : H.Execution signal :=
  execution.rebaseInitialState s1 middle_initial (Relation.ReflTransGen.single step12) rfl

/-- Rechoosing the initial witness changes neither the signal domain, positive
flow data nor the partition induced by the original execution. -/
theorem rebased_review_partition :
    rebasedExecution.reviewInducedPartition = execution.reviewInducedPartition := rfl

theorem rebased_reaches : rebasedExecution.finalState.val.1 ∈ T.goalModes :=
  ⟨⟨rfl, ConcreteExecution.members.2.2⟩, compat _ (Or.inr (Or.inr rfl))⟩

theorem rebased_witnessed_path : T.ExecutionPathWitness ready 1 (by norm_num)
    rebasedExecution.initialState rebasedExecution.finalState
    (twoPath (Clock := Nat) a a a) := by
  obtain ⟨l, he, hg, hr, _⟩ := (T.discreteStep_iff ready 1 (by norm_num)).mp step12
  have hl : l = JudgementTableau.incoming F2 := by
    obtain ⟨_, _, N, _, _, hl⟩ := he.1.1
    exact hl
  subst l
  exact .jump _ he hg hr step12 (.flow 1 (fun t => val t.val) flow (.stop _ _))

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``middle_initial, ``rebasedExecution, ``rebased_review_partition,
      ``rebased_reaches, ``rebased_witnessed_path] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"

end STLTableau.Section4.Finiteness.UntilAdmissionAudit.PrunedExecution
