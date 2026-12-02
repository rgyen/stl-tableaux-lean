/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Support.RawClosureFreeSupport
import STLTableaux.Closure.Correctness.RawRankZeroClosure
import STLTableaux.Tableau.Correctness.GeneratorPathCompleteness

/-! Accepting runs for the original raw rule schemas. The recursive closure
selector preserves the real clock names, separation, evaluated invariants
and satisfaction at each partition position. -/
namespace STLTableau.Section4.RawGenerated
open Section3
open Section3.RawClosure
variable {Clock Var : Type*} [DecidableEq Clock]

/-- A state carries its literal fresh-construction certificate, followed by
minimal restriction. This relation only refines raw minimal closures. -/
def Certified (S : Section3.StateForm Clock Var) (F : Section3.TransitionForm Clock Var) : Prop :=
  ConcreteMixed.catalogue.IsClosure (Section3.TransitionForm.ofState S) F ∧
    RawClosure.Good F ∧ F.freeClocks ⊆ S.freeClocks ∧
    ∃ H, FreshConstruction (Section3.TransitionForm.ofState S) H ∧
      ConcreteMixed.catalogue.IsClosed H ∧ Section3.SyntacticallySubsumed F H

def certifiedTableau (X : Set Var) (Xc : Set Clock) (S : Section3.StateForm Clock Var) :=
  Generated.tableau X Xc S Certified

/-- The structural certificate at every visited state of the actual run. -/
def AllCertified : Path Clock (ClosureState Clock Var) → Prop
  | .last _ s => Certified s.generator s.form
  | .step _ s tail => Certified s.generator s.form ∧ AllCertified tail

theorem valid_allCertified (X : Set Var) (Xc : Set Clock) (S : Section3.StateForm Clock Var)
    (p : Path Clock (ClosureState Clock Var)) (hp : p.valid (certifiedTableau X Xc S)) :
    AllCertified p := by
  induction p with
  | last => exact hp
  | step _ _ _ ih => exact ⟨hp.1, ih hp.2.1⟩

theorem valid_raw_of_certified (X : Set Var) (Xc : Set Clock) (S : Section3.StateForm Clock Var)
    (p : Path Clock (ClosureState Clock Var)) (hp : p.valid (certifiedTableau X Xc S)) :
    p.valid (Generated.closureTableau ConcreteMixed.catalogue X Xc S) := by
  induction p with
  | last => exact hp.1
  | step _ _ _ ih =>
    exact ⟨hp.1.1, ih hp.2.1, hp.2.2.1.1, hp.2.2.2.1.1, hp.2.2.2.2⟩

/-- The unchanged incoming resets scope the full trace. Every raw minimal
closure's free-clock bound propagates backwards along actual successor edges. -/
theorem fullTrace_free_subset (X : Set Var) (Xc : Set Clock) (S : Section3.StateForm Clock Var)
    (p : Path Clock (ClosureState Clock Var)) (hp : p.valid (certifiedTableau X Xc S))
    (he : p.firstIncoming = p.firstState.incoming) :
    p.fullTrace.freeClocks ⊆ p.firstState.generator.freeClocks := by
  induction p with
  | last e s =>
    have hf := hp.2.2.1
    change e = s.incoming at he
    subst e
    intro c hc
    apply hf
    rcases hc with hc | ⟨⟨l, hl, hcl⟩, hn⟩
    · exact Or.inl hc
    · exact Or.inr ⟨Or.inl ⟨l, hl, hcl⟩, hn⟩
  | step e s t ih =>
    have hEdge := hp.2.2.2.2
    have ht := ih hp.2.1 hEdge.2
    change e = s.incoming at he
    subst e
    intro c hc
    apply hp.1.2.2.1
    rcases hc with hc | ⟨hc, hn⟩
    · exact Or.inl hc
    · refine Or.inr ⟨?_, hn⟩
      rcases hc with ⟨l, hl, hcl⟩ | hc
      · exact Or.inl ⟨l, hl, hcl⟩
      · right
        have hnext : s.form.nextPart = some t.firstState.generator := hEdge.1
        simpa only [hnext] using ht hc

variable [Infinite Clock]

/-- Partition-position induction for raw accepting runs. The induction
hypothesis includes clock separation/readiness of the actual next generator,
not merely stability of an unrelated root formula. -/
theorem certified_generator_path_exists
    (X : Set Var) (Xc : Set Clock) (initial : Section3.StateForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (S : Section3.StateForm Clock Var) (hr : S.Ready) (hsep : separated S)
    (hst : S.UnderlyingStable σ P) (hi : S.EvaluatedInvariant σ P α k)
    (hs : S.holds σ P α k) :
    ∃ p : Path Clock (ClosureState Clock Var),
      p.firstState.generator = S ∧ p.firstIncoming = p.firstState.incoming ∧
      p.accepting (certifiedTableau X Xc initial) ∧ p.fullTrace.holds σ P α k := by
  let Inv : ClockValuation Clock → STLTableau.Judgement.Position P →
      Section3.StateForm Clock Var → Prop := fun β j N => N.Ready ∧ separated N ∧
    N.UnderlyingStable σ P ∧ N.EvaluatedInvariant σ P β j
  apply Generated.generator_path_exists_of_closure_selection X Xc initial Certified σ P Inv
    ?_ α k S ⟨hr, hsep, hst, hi⟩ hs
  intro β j N hgood hsat
  have hg := good_ofState N hgood.1 hgood.2.1
  have hsF : (Section3.TransitionForm.ofState N).holds σ P β j := ⟨hsat, trivial⟩
  have hiF : (Section3.TransitionForm.ofState N).EvaluatedInvariant σ P β j :=
    ⟨hgood.2.2.2, by intro M hm; cases hm⟩
  have hstF : (Section3.TransitionForm.ofState N).UnderlyingStable σ P := by
    simpa only [Section3.TransitionForm.UnderlyingStable,
      Section3.TransitionForm.underlyingFormulas_ofState,
      Section3.StateForm.UnderlyingStable] using hgood.2.2.1
  obtain ⟨U, H, hcU, hgU, hsU, hiU, hstU, hpath, hcH, hUH⟩ :=
    RawClosure.satisfied_closure_exists_via_rank_zero (.ofState N) hg σ P β j hsF hiF hstF
  refine ⟨U, ⟨hcU, hgU, state_closure_free_subset hcU,
    H, hpath.freshConstruction, hcH, hUH⟩, hsU, ?_⟩
  intro M hm hj
  exact ⟨hgU.ready.2 M hm, hgU.next M hm, hstU.next M hm, hiU.2 M hm hj⟩

/-- Raw counterpart of Lemma 4.33, with literal fresh-construction and
separation certificates for every state of the selected accepting path. -/
theorem generator_path_exists
    (X : Set Var) (Xc : Set Clock) (initial : Section3.StateForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (S : Section3.StateForm Clock Var) (hr : S.Ready) (hsep : separated S)
    (hst : S.UnderlyingStable σ P) (hi : S.EvaluatedInvariant σ P α k)
    (hs : S.holds σ P α k) :
    ∃ p : Path Clock (ClosureState Clock Var),
      p.firstState.generator = S ∧ p.firstIncoming = p.firstState.incoming ∧
      p.accepting (Generated.closureTableau ConcreteMixed.catalogue X Xc initial) ∧
      p.fullTrace.holds σ P α k ∧ AllCertified p := by
  obtain ⟨p, hpS, hpE, hpA, hpH⟩ :=
    certified_generator_path_exists X Xc initial σ P α k S hr hsep hst hi hs
  exact ⟨p, hpS, hpE, ⟨valid_raw_of_certified X Xc initial p hpA.1, hpA.2⟩,
    hpH, valid_allCertified X Xc initial p hpA.1⟩

/-- One raw accepting run works for every initial valuation when the initial
state has no free clocks. No clock quotient or permutation is involved. -/
theorem recognizes_of_satisfied_closed_generator
    (X : Set Var) (Xc : Set Clock) (S : Section3.StateForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (hr : S.Ready) (hsep : separated S) (hst : S.UnderlyingStable σ P)
    (hi : S.EvaluatedInvariant σ P α ⟨0, by omega⟩)
    (hs : S.holds σ P α ⟨0, by omega⟩) (hclosed : S.freeClocks = ∅) :
    (Generated.closureTableau ConcreteMixed.catalogue X Xc S).recognizes
      Generated.labels_finite σ P := by
  obtain ⟨p, hpS, hpE, hpA, hpH⟩ :=
    certified_generator_path_exists X Xc S σ P α ⟨0, by omega⟩ S hr hsep hst hi hs
  have hvalid := valid_raw_of_certified X Xc S p hpA.1
  have hrun : p.run (Generated.closureTableau ConcreteMixed.catalogue X Xc S) := by
    refine ⟨hvalid, ?_⟩
    exact ⟨(Path.first_mem_of_valid _ p hpA.1).1, hpS, hpE⟩
  have hfree : p.fullTrace.freeClocks = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro c hc
    have hcf := fullTrace_free_subset X Xc S p hpA.1 hpE hc
    rw [hpS, hclosed] at hcf
    exact hcf
  refine ⟨p, hrun, ⟨hvalid, hpA.2⟩, ?_⟩
  intro β
  have hβ := (p.fullTrace.holds_independent_of_initial_clocks σ P hfree α β
    ⟨0, by omega⟩).1 hpH
  exact Generated.atomic_trace_of_fullTrace p σ P β _ hβ

/-- Tableau completeness for the original raw rules, starting from the
clock-free formula generator of the admitted mixed grammar. -/
theorem recognizes_of_formula
    (X : Set Var) (Xc : Set Clock) (φ : Formula Var) (ready : φ.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (hst : σ.StablePartition φ P)
    (hs : σ.Satisfies φ ⟨0, le_rfl, σ.horizon_pos⟩) :
    (Generated.closureTableau ConcreteMixed.catalogue X Xc
      (Section3.StateForm.ofLocal (.predicate (.plain φ)))).recognizes
      Generated.labels_finite σ P := by
  let α : ClockValuation Clock := fun _ => 0
  apply recognizes_of_satisfied_closed_generator X Xc _ σ P α
  · simpa only [Section3.StateForm.ready_ofLocal, Local.Ready, Predicate.Ready] using ready
  · intro p q hp hq hne
    have hp' : p = .plain φ := by simpa only [Section3.StateForm.ofLocal,
      Set.mem_singleton_iff, Local.predicate.injEq] using hp
    have hq' : q = .plain φ := by simpa only [Section3.StateForm.ofLocal,
      Set.mem_singleton_iff, Local.predicate.injEq] using hq
    exact False.elim (hne (hp'.trans hq'.symm))
  · intro ψ hψ
    obtain ⟨p, hp, hpψ⟩ := hψ
    have he : p = .plain φ := by simpa only [Section3.StateForm.ofLocal, Set.mem_singleton_iff,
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
    simp only [dif_pos (Generated.partition_size_pos σ P)]
    intro t ht
    exact ((hst ⟨0, Generated.partition_size_pos σ P⟩).stable
      ⟨0, le_rfl, σ.horizon_pos⟩ t (Generated.zero_mem_first_interval σ P) ht).mp hs
  · simp [Section3.StateForm.freeClocks, Section3.StateForm.guardClocks,
      Section3.StateForm.localClocks,
      Section3.StateForm.ofLocal, Local.freeClocks, Local.toJudgement,
      Section3.Judgement.freeClocks]

/-- Initial raw run, with the construction context explicit. -/
theorem initial_run_exists
    (X : Set Var) (Q : Set Clock) (S : Section3.StateForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (ready : S.Ready) (sep : separated S)
    (stable : S.UnderlyingStable σ P) (inv : S.EvaluatedInvariant σ P α k)
    (holds : S.holds σ P α k) :
    ∃ p : Path Clock (ClosureState Clock Var),
      p.run (Generated.closureTableau ConcreteMixed.catalogue X Q S) ∧
      p.accepting (Generated.closureTableau ConcreteMixed.catalogue X Q S) ∧
      p.fullTrace.holds σ P α k := by
  obtain ⟨p, hgen, he, ha, hh, _⟩ :=
    generator_path_exists X Q S σ P α k S ready sep stable inv holds
  exact ⟨p, ⟨ha.1, Path.first_mem_of_valid _ p ha.1, hgen, he⟩, ha, hh⟩

end STLTableau.Section4.RawGenerated
