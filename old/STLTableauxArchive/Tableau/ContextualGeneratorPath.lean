import STLTableauxArchive.Tableau.Traces.TraceLabelConsequences
import STLTableaux.Tableau.Correctness.GeneratorPathCompleteness
import STLTableauxArchive.Closure.FaithfulFreeClosure
import STLTableauxArchive.Tableau.FreeSafeTableau

/-! Accepting generator paths obtained by contextual closure selection. -/
namespace STLTableau.Section4.Generated
open Section3
variable {Clock Var : Type*}

/-- In the induction for Lemma 4.33, a satisfied closure that preserves
stability and the evaluated invariant supplies both conditions for its
successor generator. -/
theorem generator_path_exists_of_preserving_closures
    (E : ClosureCatalogue Clock Var) (X : Set Var) (Xc : Set Clock)
    (initialGenerator : Section3.StateForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (select : ∀ (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
      (S : Section3.StateForm Clock Var),
      S.UnderlyingStable σ P → S.EvaluatedInvariant σ P α k → S.holds σ P α k →
      ∃ Φ : Section3.TransitionForm Clock Var,
        E.IsClosure (Section3.TransitionForm.ofState S) Φ ∧ Φ.holds σ P α k ∧
        Φ.EvaluatedInvariant σ P α k ∧ Φ.UnderlyingStable σ P)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (S : Section3.StateForm Clock Var) (hst : S.UnderlyingStable σ P)
    (hi : S.EvaluatedInvariant σ P α k) (hs : S.holds σ P α k) :
    ∃ p : Path Clock (ClosureState Clock Var),
      p.firstState.generator = S ∧ p.firstIncoming = p.firstState.incoming ∧
      p.accepting (closureTableau E X Xc initialGenerator) ∧ p.fullTrace.holds σ P α k := by
  apply generator_path_exists_of_closure_selection X Xc initialGenerator
    (fun S Φ => E.IsClosure (Section3.TransitionForm.ofState S) Φ) σ P
    (fun α k S => S.UnderlyingStable σ P ∧ S.EvaluatedInvariant σ P α k) ?_ α k S ⟨hst,hi⟩ hs
  intro β j G hgood hG
  obtain ⟨Φ, hc, hΦ, hiΦ, hstΦ⟩ := select β j G hgood.1 hgood.2 hG
  refine ⟨Φ, hc, hΦ, ?_⟩
  intro N hN hj
  exact ⟨hstΦ.next N hN, hiΦ.2 N hN hj⟩

/-- Lemma 4.33 (generator path existence). A satisfied state-form judgement
with stable underlying formulas and evaluated invariants has an accepting
path whose full trace is satisfied. -/
theorem generator_path_exists [DecidableEq Clock] [Infinite Clock]
    (X : Set Var) (Xc : Set Clock) (initialGenerator : Section3.StateForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (S : Section3.StateForm Clock Var) (hst : S.UnderlyingStable σ P)
    (hi : S.EvaluatedInvariant σ P α k) (hs : S.holds σ P α k) :
    ∃ p : Path Clock (ClosureState Clock Var),
      p.firstState.generator = S ∧ p.firstIncoming = p.firstState.incoming ∧
      p.accepting (closureTableau ConcreteContextual.catalogue X Xc initialGenerator) ∧
      p.fullTrace.holds σ P α k :=
  generator_path_exists_of_preserving_closures ConcreteContextual.catalogue X Xc
    initialGenerator σ P (fun β j G hstG hiG hsG =>
      FaithfulClosure.satisfied_closure_exists G σ P β j hsG hiG hstG) α k S hst hi hs

/-- Lemma 4.33 with the starting state exhibited as a closure and generator pair. -/
theorem generator_path_exists_with_closure [DecidableEq Clock] [Infinite Clock]
    (X : Set Var) (Xc : Set Clock) (initialGenerator : Section3.StateForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (S : Section3.StateForm Clock Var) (hst : S.UnderlyingStable σ P)
    (hi : S.EvaluatedInvariant σ P α k) (hs : S.holds σ P α k) :
    ∃ (Φ : Section3.TransitionForm Clock Var) (p : Path Clock (ClosureState Clock Var)),
      ConcreteContextual.catalogue.IsClosure (Section3.TransitionForm.ofState S) Φ ∧
      p.firstState = ⟨Φ,S⟩ ∧ p.firstIncoming = p.firstState.incoming ∧
      p.accepting (closureTableau ConcreteContextual.catalogue X Xc initialGenerator) ∧
      p.fullTrace.holds σ P α k := by
  obtain ⟨p, hpS, hpE, hpA, hpH⟩ :=
    generator_path_exists X Xc initialGenerator σ P α k S hst hi hs
  have hc := Path.first_mem_of_valid _ p hpA.1
  change ConcreteContextual.catalogue.IsClosure
    (Section3.TransitionForm.ofState p.firstState.generator) p.firstState.form at hc
  rw [hpS] at hc
  refine ⟨p.firstState.form, p, hc, ?_, hpE, hpA, hpH⟩
  cases h : p.firstState with
  | mk F G =>
      have : G = S := by simpa only [h] using hpS
      simp only [h, this]

/-- The path supplied by Lemma 4.33 is a run when it starts at a closure
of the initial generator. -/
theorem initial_run_exists [DecidableEq Clock] [Infinite Clock]
    (X : Set Var) (Xc : Set Clock) (S : Section3.StateForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hst : S.UnderlyingStable σ P) (hi : S.EvaluatedInvariant σ P α k)
    (hs : S.holds σ P α k) :
    ∃ p : Path Clock (ClosureState Clock Var),
      p.run (closureTableau ConcreteContextual.catalogue X Xc S) ∧
      p.accepting (closureTableau ConcreteContextual.catalogue X Xc S) ∧
      p.fullTrace.holds σ P α k := by
  obtain ⟨Φ,p,hc,hfirst,he,ha,hh⟩ :=
    generator_path_exists_with_closure X Xc S σ P α k S hst hi hs
  refine ⟨p, ⟨ha.1, ?_⟩, ha, hh⟩
  change ConcreteContextual.catalogue.IsClosure
    (Section3.TransitionForm.ofState p.firstState.generator) p.firstState.form ∧
    p.firstState.generator = S ∧ p.firstIncoming = p.firstState.incoming
  refine ⟨?_, ?_, he⟩
  · simpa only [hfirst] using hc
  · simp only [hfirst]

/-- A satisfied initial generator with no free clocks admits an accepting run
whose trace holds for every initial valuation. The proof selects a trace with
no free clocks. -/
theorem recognizes_of_satisfied_closed_generator [DecidableEq Clock] [Infinite Clock]
    (X : Set Var) (Xc : Set Clock) (S : Section3.StateForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock)
    (hst : S.UnderlyingStable σ P)
    (hi : S.EvaluatedInvariant σ P α ⟨0, by omega⟩)
    (hs : S.holds σ P α ⟨0, by omega⟩) (hclosed : S.freeClocks = ∅) :
    (closureTableau ConcreteContextual.catalogue X Xc S).recognizes
      labels_finite σ P := by
  obtain ⟨p,hpS,hpE,hpA,hpH⟩ :=
    generator_path_exists_of_closure_selection X Xc S
      (fun G F => ConcreteContextual.catalogue.IsClosure
        (Section3.TransitionForm.ofState G) F ∧ F.freeClocks ⊆ G.freeClocks)
      σ P (fun β j G => G.UnderlyingStable σ P ∧ G.EvaluatedInvariant σ P β j)
      (by
        intro β j G hgood hG
        obtain ⟨F,hc,hf,hiF,hstF,hfree⟩ :=
          FaithfulClosure.satisfied_closure_exists_free G σ P β j hG hgood.2 hgood.1
        exact ⟨F,⟨hc,hfree⟩,hf,fun N hn hk => ⟨hstF.next N hn,hiF.2 N hn hk⟩⟩)
      α ⟨0,by omega⟩ S ⟨hst,hi⟩ hs
  have hv := valid_of_freeSafe_valid X Xc S p hpA.1
  have hr : p.run (closureTableau ConcreteContextual.catalogue X Xc S) := by
    refine ⟨hv,?_,hpS,hpE⟩
    exact (Path.first_mem_of_valid _ p hv)
  have hf := trace_freeClocks_subset_generator X Xc S p hpA.1 hpE
  have hfclosed : (p.trace labels labels_finite).freeClocks = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro c hc
    have hm := hf hc
    rw [hpS,hclosed] at hm
    exact hm
  exact Tableau.recognizes_of_closed_trace _ labels_finite σ P p hr
    ⟨hv,hpA.2⟩ hfclosed α (atomic_trace_of_fullTrace p σ P α _ hpH)

/-- Theorem 4.34 (tableau completeness). Satisfaction at time zero implies
recognition with respect to the given fully stable partition. -/
theorem recognizes_of_formula [DecidableEq Clock] [Infinite Clock]
    (X : Set Var) (Xc : Set Clock) (φ : Formula Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (hst : σ.StablePartition φ P)
    (hs : σ.Satisfies φ ⟨0,le_rfl,σ.horizon_pos⟩) :
    (closureTableau ConcreteContextual.catalogue X Xc
      (Section3.StateForm.ofLocal (.predicate (.plain φ)))).recognizes labels_finite σ P := by
  let α : ClockValuation Clock := fun _ => 0
  apply recognizes_of_satisfied_closed_generator X Xc _ σ P α
  · intro ψ hψ
    obtain ⟨p,hp,hpψ⟩ := hψ
    have he : p = .plain φ := by simpa only [Section3.StateForm.ofLocal,Set.mem_singleton_iff,
      Local.predicate.injEq] using hp
    subst p
    simpa only [Predicate.formula] using (hpψ ▸ hst)
  · intro l hl
    have he : l = .predicate (.plain φ) := hl
    subst l
    intro hk
    trivial
  · refine ⟨by simp [Section3.StateForm.ofLocal], ?_⟩
    intro l hl
    have he : l = .predicate (.plain φ) := hl
    subst l
    change if h : 0 < P.size then _ else False
    simp only [dif_pos (partition_size_pos σ P)]
    intro t ht
    exact ((hst ⟨0,partition_size_pos σ P⟩).stable
      ⟨0,le_rfl,σ.horizon_pos⟩ t (zero_mem_first_interval σ P) ht).mp hs
  · simp [Section3.StateForm.freeClocks, Section3.StateForm.guardClocks, Section3.StateForm.localClocks,
      Section3.StateForm.ofLocal, Section3.Local.freeClocks, Section3.Local.toJudgement, Section3.Judgement.freeClocks]

end STLTableau.Section4.Generated
