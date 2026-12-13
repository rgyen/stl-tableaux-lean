import STLTableauxArchive.Automata.Recognition.Support.ExecutionSuffixPartition
import STLTableauxArchive.Automata.Recognition.ExecutionFlowPartition

namespace STLTableau.Section4.Tableau
variable {Clock Var State : Type*} (T : Tableau Clock Var State)

/-- Start from the execution's flow partition, not its expanded discrete path.
Every actual flow keeps its original interval, duration and numerical labels.
Early stopping adds at most one unexecuted suffix; no atom assertion is made
on that suffix. Arbitrary internal jump blocks require no extra hypotheses.
This result does not identify the flow indices with tableau trace indices. -/
theorem exists_projected_flow_partition
    (h : T.TranslationReady) (τ : ℝ) (hτ : 0 < τ)
    {σ : FiniteSignal T.HAVar} (e : (T.toAutomaton h τ hτ).Execution σ)
    {ρ : FiniteSignal Var} (hproj : T.ProjectsTo σ ρ) :
    ∃ (P : IntervalPartition ρ.domain) (hcount : e.count ≤ P.size),
      P.size ≤ e.count + 1 ∧
      (∀ i : Fin e.count,
        P.interval ⟨i.val, lt_of_lt_of_le i.isLt hcount⟩ = e.flowPartition.interval i) ∧
      (∀ i : Fin e.count,
        STLTableau.Judgement.duration P ⟨i.val, lt_of_lt_of_le i.isLt hcount⟩ =
          e.duration i) ∧
      ∀ (i : Fin e.count) (a : AtomicProposition Var),
        Section3.Local.predicate (.plain (.atom a)) ∈ T.label (e.start i).val.1.val →
        ∀ u : ρ.Time,
          u.val ∈ (P.interval ⟨i.val, lt_of_lt_of_le i.isLt hcount⟩).carrier →
          a.Holds (ρ.value u) := by
  obtain ⟨P, hcount, hpieces, hfull, hearly⟩ := e.exists_completed_raw_flow_partition
  have hcover : (⋃ i, (P.interval i).carrier) = ρ.domain := by
    simpa only [FiniteSignal.domain, hproj.1] using P.covers
  let Q : IntervalPartition ρ.domain := { P with covers := hcover }
  have hbound : P.size ≤ e.count + 1 := by
    rcases lt_or_eq_of_le e.last_le_horizon with he | he
    · obtain ⟨_, hsize, _⟩ := hearly he
      omega
    · have := hfull he
      omega
  refine ⟨Q, hcount, hbound, hpieces, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    change (P.interval _).right - (P.interval _).left = (e.duration i : ℝ)
    rw [hpieces i]
    exact (e.duration_eq i).symm
  · intro i a ha u hu
    have hu' : u.val ∈ (e.flowPartition.interval i).carrier := by
      change u.val ∈ (P.interval _).carrier at hu
      rwa [hpieces i] at hu
    let t : σ.Time := ⟨u.val, u.property.1, hproj.1.symm ▸ u.property.2⟩
    exact T.flowPartition_projected_atom h τ hτ e hproj i t u rfl hu' a ha

end STLTableau.Section4.Tableau
