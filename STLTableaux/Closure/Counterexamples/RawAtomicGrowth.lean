/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Counterexamples.RawAcceptingGrowth

/-! The fixed-palette obstruction holds already for the actual atomic trace.
No assumption that unprinted non-atomic annotations are satisfied is used. -/
namespace STLTableau.Section3.RawAccumulation
open STLTableau.Section4
open RawClosure
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]

omit [DecidableEq Clock] [Infinite Clock] in
private theorem carries_card {φ : Formula Var} {S : Section3.StateForm Clock Var}
    {C : Finset Clock} (hC : Carries φ S C) :
    C.card ≤ (Section3.TransitionForm.ofState S).allClocks_finite.toFinset.card := by
  apply Finset.card_le_card
  intro c hc
  apply (Set.Finite.mem_toFinset _).2
  obtain ⟨d, b, q, hp⟩ := hC c hc
  apply current_subset_all (.ofState S)
  exact Or.inl (Or.inr (local_predicate_support hp (by simp [clocks, Judgement.freeClocks])))

/-- Even atomic-trace satisfaction forces the same clock-count lower bound
when the delayed body is atomic. -/
theorem accepting_atomic_prefix_lower_bound
    (X : Set Var) (Xc : Set Clock) (initial : Section3.StateForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (φ : Formula Var)
    (hAtom : (Predicate.plain (Clock := Clock) φ).IsAtomic)
    (n : ℕ) (p : Path Clock (ClosureState Clock Var))
    (hp : p.accepting (Generated.closureTableau ConcreteMixed.catalogue X Xc initial))
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hs : (p.trace Generated.labels Generated.labels_finite).holds σ P α k)
    (hr : Local.predicate (.plain (root φ)) ∈ p.firstState.generator.locals)
    (hready : p.firstState.generator.Ready)
    (C : Finset Clock) (hC : Carries φ p.firstState.generator C)
    (hf : ∀ j < n, ∀ hj : k.val + j < P.size, ∀ β : ClockValuation Clock,
      ¬ Judgement.holds σ P β ⟨k.val + j, by omega⟩ (.predicate (.plain φ))) :
    ∃ s, Occurs s p ∧ C.card + n ≤
      (Section3.TransitionForm.ofState s.generator).allClocks_finite.toFinset.card := by
  induction n generalizing p α k C with
  | zero =>
    refine ⟨p.firstState, ?_, carries_card hC⟩
    cases p <;> simp [Occurs, Path.firstState]
  | succ n ih =>
    cases p with
    | last e s =>
      have hc : ConcreteMixed.catalogue.IsClosure (.ofState s.generator) s.form := hp.1
      have hcurReady := ConcreteMixed.closure_ready hc
        ((Section3.TransitionForm.ready_ofState _).2 hready)
      have hno : Local.predicate (.plain φ) ∉ s.form.current.locals := by
        intro hl
        have hφ := hs.2 (.predicate (.plain φ)) ⟨hl, hAtom⟩
        by_cases hk : k.val < P.size
        · exact hf 0 (by omega) (by simpa using hk) _ hφ
        · simp [Local.holds, Local.toJudgement, Judgement.holds, hk] at hφ
      obtain ⟨N, C', hn, _, _, _⟩ := closed_growth hc.closed hcurReady hc.extension hr hno C hC
      have hfinal : s.form.nextPart = none := hp.2
      rw [hfinal] at hn
      cases hn
    | step e s tail =>
      have hc : ConcreteMixed.catalogue.IsClosure (.ofState s.generator) s.form := hp.1.1
      have hcurReady := ConcreteMixed.closure_ready hc
        ((Section3.TransitionForm.ready_ofState _).2 hready)
      have hk : k.val < P.size := by
        by_contra hn
        simp [Path.trace, Trace.holds, Trace.holdsWith, hn] at hs
      have hno : Local.predicate (.plain φ) ∉ s.form.current.locals := by
        intro hl
        exact hf 0 (by omega) (by simpa using hk) _ (hs.1.2 _ ⟨hl, hAtom⟩)
      obtain ⟨N, C', hn, hrN, hCN, hcard⟩ :=
        closed_growth hc.closed hcurReady hc.extension hr hno C hC
      have hedge : s.edge tail.firstIncoming tail.firstState := hp.1.2.2.2.2
      have hN : N = tail.firstState.generator := Option.some.inj (hn.symm.trans hedge.1)
      subst N
      have htail : (tail.trace Generated.labels Generated.labels_finite).holds σ P
          (ClockResetSet.elapse (e.resets.apply α) (STLTableau.Judgement.duration P ⟨k.val,hk⟩))
          ⟨k.val + 1, by omega⟩ := by
        simpa only [Path.trace, Trace.holds, Trace.holdsWith, dif_pos hk] using hs.2
      obtain ⟨t, ht, hbound⟩ := ih tail ⟨hp.1.2.1, hp.2⟩ _ _ htail hrN (hcurReady.2 _ hn) C' hCN (by
        intro j hj hjP β
        simpa only [Nat.add_assoc, Nat.add_comm 1 j] using
          hf (j + 1) (by omega) (by simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hjP) β)
      refine ⟨t, Or.inr ht, ?_⟩
      omega

/-- Any given finite clock palette fails on an explicit stable instance of
one fixed normalized formula, even for atomic-trace recognition. -/
theorem no_fixed_palette_for_atomic_runs (Q : Finset Nat)
    (p : Path Nat (ClosureState Nat Unit))
    (hfirst : p.firstState.generator = initial)
    (hp : p.accepting (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial))
    (hs : (p.trace Generated.labels Generated.labels_finite).holds
      (Delayed.signal (Q.card + 1)) (Delayed.partition (Q.card + 1))
      (fun _ => 0) ⟨0, by simp [Delayed.partition_size]⟩) :
    ∃ s, Occurs s p ∧
      ¬ (Section3.TransitionForm.ofState s.generator).allClocks ⊆ (Q : Set Nat) := by
  have hr : Local.predicate (.plain (root Delayed.atom)) ∈ p.firstState.generator.locals := by
    rw [hfirst]
    rfl
  obtain ⟨s, hsp, hb⟩ := accepting_atomic_prefix_lower_bound Set.univ Set.univ initial
    (Delayed.signal (Q.card + 1)) (Delayed.partition (Q.card + 1)) Delayed.atom
    (by trivial) (Q.card + 1) p hp (fun _ => 0) ⟨0, by simp [Delayed.partition_size]⟩ hs hr (by
      rw [hfirst]
      simpa only [initial, Section3.StateForm.ready_ofLocal, Local.Ready, Predicate.Ready] using
        (root_ready (φ := Delayed.atom) (.atom _))) ∅ (by simp [Carries]) (by
      intro j hj hjP β
      simpa only [Fin.val_mk, Nat.zero_add] using
        (Delayed.atom_false_prefix (Q.card + 1) j hj (by simpa using hjP) β))
  refine ⟨s, hsp, ?_⟩
  intro hsub
  have hc : (Section3.TransitionForm.ofState s.generator).allClocks_finite.toFinset.card ≤
      Q.card := Finset.card_le_card (by
        intro c hc
        exact hsub ((Set.Finite.mem_toFinset _).1 hc))
  simp only [Finset.card_empty, zero_add] at hb
  omega

omit [Infinite Clock] in
private theorem occurs_raw_closure (X : Set Var) (Xc : Set Clock)
    (S : Section3.StateForm Clock Var) (p : Path Clock (ClosureState Clock Var))
    (hp : p.valid (Generated.closureTableau ConcreteMixed.catalogue X Xc S))
    (s : ClosureState Clock Var) (hs : Occurs s p) :
    ConcreteMixed.catalogue.IsClosure (.ofState s.generator) s.form := by
  induction p with
  | last e t => subst s; exact hp
  | step e t tail ih =>
    rcases hs with rfl | hs
    · exact hp.1
    · exact ih hp.2.1 hs

/-- Finite support of the raw closure states fails already for the printed
atomic trace. Neither separation nor non-atomic trace satisfaction is assumed. -/
theorem no_fixed_palette_for_atomic_state_forms (Q : Finset Nat)
    (p : Path Nat (ClosureState Nat Unit)) (hfirst : p.firstState.generator = initial)
    (hp : p.accepting (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial))
    (hs : (p.trace Generated.labels Generated.labels_finite).holds
      (Delayed.signal (Q.card + 1)) (Delayed.partition (Q.card + 1))
      (fun _ => 0) ⟨0, by simp [Delayed.partition_size]⟩) :
    ∃ s, Occurs s p ∧ ¬ s.form.allClocks ⊆ (Q : Set Nat) := by
  obtain ⟨s, hsp, hbad⟩ := no_fixed_palette_for_atomic_runs Q p hfirst hp hs
  refine ⟨s, hsp, fun hsub => hbad ?_⟩
  exact (subsumed_allClocks (occurs_raw_closure _ _ _ p hp.1 s hsp).extension).trans hsub

/-- The original infinite-clock raw tableau really recognizes each of the
signals on its given stable partition, for every initial valuation. -/
theorem raw_recognizes_delayed (n : ℕ) :
    (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial).recognizes
      Generated.labels_finite (Delayed.signal n) (Delayed.partition n) := by
  simpa only [initial] using
    (RawGenerated.recognizes_of_formula (Clock := Nat) Set.univ Set.univ (root Delayed.atom)
      (root_ready (.atom _)) (Delayed.signal n) (Delayed.partition n)
      (Delayed.partition_stable n) (Delayed.initially_satisfied n))

/-- Combined concrete counterexample to formula-uniform fixed-clock
allocation on every supplied stable partition, including atomic recognition. -/
theorem atomic_fixed_formula_counterexample (Q : Finset Nat) :
    (root Delayed.atom).NormalizedReady ∧
    (Delayed.signal (Q.card + 1)).StablePartition
      (root Delayed.atom) (Delayed.partition (Q.card + 1)) ∧
    (Delayed.signal (Q.card + 1)).Satisfies (root Delayed.atom)
      ⟨0, le_rfl, (Delayed.signal (Q.card + 1)).horizon_pos⟩ ∧
    (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial).recognizes
      Generated.labels_finite (Delayed.signal (Q.card + 1)) (Delayed.partition (Q.card + 1)) ∧
    (∀ p : Path Nat (ClosureState Nat Unit),
      p.run (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial) →
      p.accepting (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial) →
      (p.trace Generated.labels Generated.labels_finite).holds
        (Delayed.signal (Q.card + 1)) (Delayed.partition (Q.card + 1))
        (fun _ => 0) ⟨0, by simp [Delayed.partition_size]⟩ →
      ∃ s, Occurs s p ∧ ¬ s.form.allClocks ⊆ (Q : Set Nat)) := by
  refine ⟨Delayed.root_normalized, Delayed.partition_stable _, Delayed.initially_satisfied _,
    raw_recognizes_delayed _, ?_⟩
  intro p hrun hacc htrace
  exact no_fixed_palette_for_atomic_state_forms Q p hrun.2.2.1 hacc htrace

end STLTableau.Section3.RawAccumulation
