import STLTableauxArchive.Finiteness.OriginalPathInclusion
import STLTableauxArchive.Finiteness.Bounds.SelectedRootCount
import STLTableauxArchive.Finiteness.SatisfiedDerivesRun
import STLTableauxArchive.Finiteness.RevisedRunFinitePath
import STLTableauxArchive.Finiteness.AllocatedRootPaths
import STLTableauxArchive.Tableau.ContextualGeneratorPath
import STLTableauxArchive.Finiteness.ClockAllocation.TypedRootPath
import STLTableauxArchive.Finiteness.UniformRootPath

/-! Path and palette results starting from the contextual closure tableau. -/
namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]

/-- Lemma 4.33 applied to the initial generator. The accepting run has a
satisfied full trace at the chosen initial clock valuation. -/
theorem original_satisfied_run_of_formula
    (X : Set Var) (Q : Set Clock) (φ : Formula Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (hst : σ.StablePartition φ P) (hs : σ.Satisfies φ ⟨0,le_rfl,σ.horizon_pos⟩) :
    ∃ p : Path Clock (ClosureState Clock Var),
      p.run (Generated.closureTableau ConcreteContextual.catalogue X Q
        (Section3.StateForm.ofLocal (.predicate (.plain φ)))) ∧
      p.accepting (Generated.closureTableau ConcreteContextual.catalogue X Q
        (Section3.StateForm.ofLocal (.predicate (.plain φ)))) ∧
      p.fullTrace.holds σ P α ⟨0,by omega⟩ := by
  apply Generated.initial_run_exists X Q _ σ P α ⟨0,by omega⟩
  · intro ψ hψ
    obtain ⟨p,hp,hpψ⟩ := hψ
    have he : p = .plain φ := by simpa only [Section3.StateForm.ofLocal,
      Set.mem_singleton_iff,Local.predicate.injEq] using hp
    subst p
    simpa only [Section3.Predicate.formula] using (hpψ ▸ hst)
  · intro l hl
    have he : l = .predicate (.plain φ) := hl
    subst l
    intro hk
    trivial
  · refine ⟨by simp [Section3.StateForm.ofLocal],?_⟩
    intro l hl
    have he : l = .predicate (.plain φ) := hl
    subst l
    change if h : 0 < P.size then _ else False
    simp only [dif_pos (Generated.partition_size_pos σ P)]
    intro t ht
    exact ((hst ⟨0,Generated.partition_size_pos σ P⟩).stable
      ⟨0,le_rfl,σ.horizon_pos⟩ t (Generated.zero_mem_first_interval σ P) ht).mp hs

/-- For the same signal, partition, and initial clock valuation, the original
tableau has a satisfied accepting full trace if and only if the derivation
tableau does. -/
theorem step1_satisfied_accepting_iff
    (X : Set Var) (Q : Set Clock) (φ : Formula Var) (hφ : φ.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (hst : σ.StablePartition φ P)
    (α : ClockValuation Clock) :
    (∃ p : Path Clock (ClosureState Clock Var),
      p.run (Generated.closureTableau ConcreteContextual.catalogue X Q
        (Section3.StateForm.ofLocal (.predicate (.plain φ)))) ∧
      p.accepting (Generated.closureTableau ConcreteContextual.catalogue X Q
        (Section3.StateForm.ofLocal (.predicate (.plain φ)))) ∧
      p.fullTrace.holds σ P α ⟨0,by omega⟩) ↔
    (∃ p : Path Clock (Section3.TransitionForm Clock Var),
      p.run (JudgementTableau.tableau X Q (Section3.StateForm.ofLocal (.predicate (.plain φ))) Derives) ∧
      p.accepting (JudgementTableau.tableau X Q (Section3.StateForm.ofLocal (.predicate (.plain φ))) Derives) ∧
      (JudgementTableau.fullTrace p).holds σ P α ⟨0,by omega⟩) := by
  constructor
  · rintro ⟨p,hr,ha,hs⟩
    have hready : (Section3.StateForm.ofLocal (Clock := Clock) (.predicate (.plain φ))).Ready :=
      (Section3.StateForm.ready_ofLocal _).2 hφ
    have hm := original_accepting_run_forward X Q _ hready p hr ha
    refine ⟨JudgementTableau.forgetGenerator p,hm.1,hm.2,?_⟩
    rw [JudgementTableau.full_trace_forward]
    exact hs
  · rintro ⟨p,hr,ha,hs⟩
    exact original_satisfied_run_of_formula X Q φ σ P α hst
      (formula_of_satisfied_derives_run X Q φ σ P α p hr ha hs)

/-- The same construction starting from an arbitrary satisfied original
closure-tableau run, using the already verified Step 1 full-trace equivalence. -/
theorem origin_certified_path_of_original_run
    (X : Set Var) (Q : Set Clock) (φ : Formula Var) (hReady : φ.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (hStable : σ.StablePartition φ P) (p : Path Clock (ClosureState Clock Var))
    (hr : p.run (Generated.closureTableau ConcreteContextual.catalogue X Q
      (Section3.StateForm.ofLocal (.predicate (.plain φ)))))
    (ha : p.accepting (Generated.closureTableau ConcreteContextual.catalogue X Q
      (Section3.StateForm.ofLocal (.predicate (.plain φ)))))
    (hs : p.fullTrace.holds σ P α ⟨0,by omega⟩) :
    ∃ q : Path Clock (Section3.TransitionForm Clock Var),
      q.run (JudgementTableau.tableau X Q (plainInitialState (Clock := Clock) φ) Derives) ∧
      q.accepting (JudgementTableau.tableau X Q (plainInitialState (Clock := Clock) φ) Derives) ∧
      (JudgementTableau.fullTrace q).holds σ P α ⟨0,by omega⟩ ∧
      Subgraph.AllStates {F | OriginCertifiedState σ P F} q := by
  obtain ⟨q,hq,haq,hsq⟩ := (step1_satisfied_accepting_iff X Q φ hReady σ P hStable α).1 ⟨p,hr,ha,hs⟩
  exact origin_certified_path_of_satisfied_run X Q φ hReady σ P α hStable q hq haq hsq

/-- Constructs a bounded path from a satisfied accepting full trace of the
original closure tableau. -/
theorem uniform_root_path_of_original_run
    (X : Set Var) (Q : Set Clock) (φ : Formula Var) (hReady : φ.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (hStable : σ.StablePartition φ P) (p : Path Clock (ClosureState Clock Var))
    (hr : p.run (Generated.closureTableau ConcreteContextual.catalogue X Q
      (Section3.StateForm.ofLocal (.predicate (.plain φ)))))
    (ha : p.accepting (Generated.closureTableau ConcreteContextual.catalogue X Q
      (Section3.StateForm.ofLocal (.predicate (.plain φ)))))
    (hs : p.fullTrace.holds σ P α ⟨0,by omega⟩) :
    ∃ q : Path Clock (Section3.TransitionForm Clock Var),
      q.run (JudgementTableau.tableau X Q (plainInitialState (Clock := Clock) φ) Derives) ∧
      q.accepting (JudgementTableau.tableau X Q (plainInitialState (Clock := Clock) φ) Derives) ∧
      (JudgementTableau.fullTrace q).holds σ P α ⟨0,by omega⟩ ∧
      Subgraph.AllStates {F | UniformStateBounds (rootStepBudget φ) F ∧
        Finiteness.FormFormulasBelow φ F ∧ OriginCertifiedState σ P F} q := by
  obtain ⟨q,hq,haq,hsq⟩ := (step1_satisfied_accepting_iff X Q φ hReady σ P hStable α).1 ⟨p,hr,ha,hs⟩
  exact uniform_root_path_of_satisfied_run X Q φ hReady σ P α hStable q hq haq hsq

/-- The same allocated construction from the original closure tableau on the
same signal and fully stable partition. -/
theorem allocated_root_path_of_original_run
    (X : Set Var) (Q₀ : Set Clock) (Q : Finset Clock) (φ : Formula Var)
    (hQ : 4*rootStepBudget φ ≤ Q.card) (hReady : φ.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (hStable : σ.StablePartition φ P) (p : Path Clock (ClosureState Clock Var))
    (hr : p.run (Generated.closureTableau ConcreteContextual.catalogue X Q₀
      (Section3.StateForm.ofLocal (.predicate (.plain φ)))))
    (ha : p.accepting (Generated.closureTableau ConcreteContextual.catalogue X Q₀
      (Section3.StateForm.ofLocal (.predicate (.plain φ)))))
    (hs : p.fullTrace.holds σ P α ⟨0,by omega⟩) :
    ∃ q : Path Clock (Section3.TransitionForm Clock Var),
      q.run (JudgementTableau.tableau X (Q : Set Clock) (plainInitialState (Clock := Clock) φ) FreeDerives) ∧
      q.accepting (JudgementTableau.tableau X (Q : Set Clock) (plainInitialState (Clock := Clock) φ) FreeDerives) ∧
      q.run (JudgementTableau.tableau X (Q : Set Clock) (plainInitialState (Clock := Clock) φ) Derives) ∧
      q.accepting (JudgementTableau.tableau X (Q : Set Clock) (plainInitialState (Clock := Clock) φ) Derives) ∧
      (∀β : ClockValuation Clock,(JudgementTableau.fullTrace q).holds σ P β ⟨0,by omega⟩) ∧
      Subgraph.AllStates {F | F.allClocks ⊆ (Q : Set Clock) ∧
        F.current.locals_finite.toFinset.card ≤ rootStepBudget φ+3} q := by
  obtain ⟨q,hq,haq,hsq⟩ := (step1_satisfied_accepting_iff X Q₀ φ hReady σ P hStable α).1 ⟨p,hr,ha,hs⟩
  exact allocated_root_path_of_satisfied_run X Q₀ Q φ hQ hReady σ P α hStable q hq haq hsq

/-- The actual finite-tableau construction from an arbitrary satisfied original
closure-tableau run. No equality of full-trace languages is asserted. -/
theorem finiteRootTableau_accepting_path_of_original_run
    (X : Set Var) (Q₀ : Set Clock) (root : Formula Var) (hReady : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (hStable : σ.StablePartition root P) (p : Path Clock (ClosureState Clock Var))
    (hr : p.run (Generated.closureTableau ConcreteContextual.catalogue X Q₀
      (Section3.StateForm.ofLocal (.predicate (.plain root)))))
    (ha : p.accepting (Generated.closureTableau ConcreteContextual.catalogue X Q₀
      (Section3.StateForm.ofLocal (.predicate (.plain root)))))
    (hs : p.fullTrace.holds σ P α ⟨0,by omega⟩) :
    ∃q : Path Clock (Section3.TransitionForm Clock Var),
      q.run (finiteRootTableau (Clock := Clock) X root) ∧
      q.accepting (finiteRootTableau (Clock := Clock) X root) ∧
      ∀β : ClockValuation Clock,(JudgementTableau.fullTrace q).holds σ P β ⟨0,by omega⟩ := by
  obtain ⟨q,hq,haq,hsq⟩ := (step1_satisfied_accepting_iff X Q₀ root hReady σ P hStable α).1 ⟨p,hr,ha,hs⟩
  exact finiteRootTableau_accepting_path_of_revised_run X Q₀ root hReady σ P α hStable q hq haq hsq

end STLTableau.Section4.Finiteness
