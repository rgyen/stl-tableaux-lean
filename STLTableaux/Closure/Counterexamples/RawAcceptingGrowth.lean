/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Counterexamples.RawGeneratorGrowth
import STLTableaux.Closure.Counterexamples.RawDelayedSignal

/-! Arbitrarily large actual successor generators on satisfied, certified raw
accepting runs of one fixed formula. Existing clock names are never changed. -/
namespace STLTableau.Section3.RawAccumulation
open STLTableau.Section4
open RawClosure
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]

def Occurs (s : ClosureState Clock Var) : Path Clock (ClosureState Clock Var) → Prop
  | .last _ t => s = t
  | .step _ t tail => s = t ∨ Occurs s tail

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

/-- In every literal raw accepting run, n consecutive body-false positions
force at least n additional distinct clock names in a visited generator. -/
theorem accepting_prefix_lower_bound
    (X : Set Var) (Xc : Set Clock) (initial : Section3.StateForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (φ : Formula Var)
    (n : ℕ) (p : Path Clock (ClosureState Clock Var))
    (hp : p.accepting (Generated.closureTableau ConcreteMixed.catalogue X Xc initial))
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hs : p.fullTrace.holds σ P α k)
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
      have hk : k.val < P.size := by
        by_contra hkn
        have hplain := hs.2 (.predicate (.plain (root φ))) (hc.extension.current.locals hr)
        simp [Local.holds, Local.toJudgement, Judgement.holds, hkn] at hplain
      have hno : Local.predicate (.plain φ) ∉ s.form.current.locals := by
        intro hl
        exact hf 0 (by omega) (by simpa using hk) _ (hs.2 _ hl)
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
        simp [Path.fullTrace, Path.trace, Trace.holds, Trace.holdsWith, hn] at hs
      have hno : Local.predicate (.plain φ) ∉ s.form.current.locals := by
        intro hl
        exact hf 0 (by omega) (by simpa using hk) _ (hs.1.2 _ hl)
      obtain ⟨N, C', hn, hrN, hCN, hcard⟩ :=
        closed_growth hc.closed hcurReady hc.extension hr hno C hC
      have hedge : s.edge tail.firstIncoming tail.firstState := hp.1.2.2.2.2
      have hN : N = tail.firstState.generator := Option.some.inj (hn.symm.trans hedge.1)
      subst N
      have htail : tail.fullTrace.holds σ P
          (ClockResetSet.elapse (e.resets.apply α) (STLTableau.Judgement.duration P ⟨k.val,hk⟩))
          ⟨k.val + 1, by omega⟩ := by
        simpa only [Path.fullTrace, Path.trace, Trace.holds, Trace.holdsWith, dif_pos hk] using hs.2
      obtain ⟨t, ht, hbound⟩ := ih tail ⟨hp.1.2.1, hp.2⟩ _ _ htail hrN (hcurReady.2 _ hn) C' hCN (by
        intro j hj hjP β
        simpa only [Nat.add_assoc, Nat.add_comm 1 j] using
          hf (j + 1) (by omega) (by simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hjP) β)
      refine ⟨t, Or.inr ht, ?_⟩
      omega

/-- The fixed formula's clock-free initial generator. -/
def initial : Section3.StateForm Nat Unit :=
  Section3.StateForm.ofLocal (.predicate (.plain (root Delayed.atom)))

/-- These are real satisfied accepting runs, with all the structural and
semantic certificates of the raw completeness construction. -/
theorem delayed_accepting_exists (n : ℕ) :
    ∃ p : Path Nat (ClosureState Nat Unit),
      p.firstState.generator = initial ∧
      p.run (RawGenerated.certifiedTableau Set.univ Set.univ initial) ∧
      p.accepting (RawGenerated.certifiedTableau Set.univ Set.univ initial) ∧
      p.fullTrace.holds (Delayed.signal n) (Delayed.partition n) (fun _ => 0) ⟨0, by
        simp [Delayed.partition_size]⟩ := by
  have hr : initial.Ready := by
    simpa only [initial, Section3.StateForm.ready_ofLocal, Local.Ready, Predicate.Ready] using
      (root_ready (φ := Delayed.atom) (.atom _))
  have hsep : separated initial := by
    intro p q hp hq hne
    have hp' : p = .plain (root Delayed.atom) := Local.predicate.inj hp
    have hq' : q = .plain (root Delayed.atom) := Local.predicate.inj hq
    exact (hne (hp'.trans hq'.symm)).elim
  have hst : initial.UnderlyingStable (Delayed.signal n) (Delayed.partition n) := by
    intro ψ hψ
    obtain ⟨p, hp, he⟩ := hψ
    have hp' : p = .plain (root Delayed.atom) := Local.predicate.inj hp
    subst p
    simpa only [Predicate.formula] using (he ▸ Delayed.partition_stable n)
  have hi : initial.EvaluatedInvariant (Delayed.signal n) (Delayed.partition n)
      (fun _ => 0) ⟨0, by simp [Delayed.partition_size]⟩ := by
    intro l hl
    have he : l = .predicate (.plain (root Delayed.atom)) := hl
    subst l
    intro hk
    trivial
  have hs : initial.holds (Delayed.signal n) (Delayed.partition n)
      (fun _ => 0) ⟨0, by simp [Delayed.partition_size]⟩ := by
    refine ⟨by simp [initial, Section3.StateForm.ofLocal], ?_⟩
    intro l hl
    have he : l = .predicate (.plain (root Delayed.atom)) := hl
    subst l
    change if h : 0 < (Delayed.partition n).size then _ else False
    rw [dif_pos (by simp [Delayed.partition_size])]
    intro t ht
    apply (Delayed.root_holds n t).2
    have hpiece := (Delayed.piece_mem n ⟨0, by simp [Delayed.partition_size]⟩ t.val).1 ht
    simp only [Nat.cast_zero, zero_add] at hpiece
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  obtain ⟨p, hpS, hpE, hpA, hpH⟩ :=
    RawGenerated.certified_generator_path_exists Set.univ Set.univ initial
      (Delayed.signal n) (Delayed.partition n) (fun _ => 0) ⟨0, by simp [Delayed.partition_size]⟩
      initial hr hsep hst hi hs
  exact ⟨p, hpS, ⟨hpA.1, (Path.first_mem_of_valid _ p hpA.1), hpS, hpE⟩, hpA, hpH⟩

/-- Forgetting construction certificates gives an accepting run in the
original raw minimal-closure tableau, with exactly the same clock names. -/
theorem delayed_raw_accepting_exists (n : ℕ) :
    ∃ p : Path Nat (ClosureState Nat Unit),
      p.firstState.generator = initial ∧
      p.run (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial) ∧
      p.accepting (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial) ∧
      p.fullTrace.holds (Delayed.signal n) (Delayed.partition n) (fun _ => 0)
        ⟨0, by simp [Delayed.partition_size]⟩ ∧ RawGenerated.AllCertified p := by
  obtain ⟨p, hfirst, hrun, hacc, hholds⟩ := delayed_accepting_exists n
  have hv := RawGenerated.valid_raw_of_certified Set.univ Set.univ initial p hacc.1
  exact ⟨p, hfirst, ⟨hv, Path.first_mem_of_valid _ p hv, hfirst, hrun.2.2.2⟩,
    ⟨hv, hacc.2⟩, hholds, RawGenerated.valid_allCertified _ _ _ p hacc.1⟩

/-- The clock *count*, not just the numerical choice of fresh names, grows
without a formula-only bound along actual satisfied raw accepting runs. -/
theorem unbounded_successive_generators (n : ℕ) :
    ∃ (p : Path Nat (ClosureState Nat Unit)) (s : ClosureState Nat Unit),
      p.run (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial) ∧
      p.accepting (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial) ∧
      p.fullTrace.holds (Delayed.signal n) (Delayed.partition n) (fun _ => 0)
        ⟨0, by simp [Delayed.partition_size]⟩ ∧ Occurs s p ∧
      n ≤ (Section3.TransitionForm.ofState s.generator).allClocks_finite.toFinset.card := by
  obtain ⟨p, hfirst, hrun, hacc, hholds, _⟩ := delayed_raw_accepting_exists n
  have hr : Local.predicate (.plain (root Delayed.atom)) ∈ p.firstState.generator.locals := by
    rw [hfirst]
    rfl
  obtain ⟨s, hsp, hb⟩ := accepting_prefix_lower_bound Set.univ Set.univ initial
    (Delayed.signal n) (Delayed.partition n) Delayed.atom n p hacc (fun _ => 0)
    ⟨0, by simp [Delayed.partition_size]⟩ hholds hr (by
      rw [hfirst]
      simpa only [initial, Section3.StateForm.ready_ofLocal, Local.Ready, Predicate.Ready] using
        (root_ready (φ := Delayed.atom) (.atom _))) ∅ (by simp [Carries]) (by
      intro j hj hjP β
      simpa only [Fin.val_mk, Nat.zero_add] using
        (Delayed.atom_false_prefix n j hj (by simpa using hjP) β))
  exact ⟨p, s, hrun, hacc, hholds, hsp, by simpa using hb⟩

/-- A quantified obstruction to a fixed palette for the literal raw
construction: the signal has Q.card + 1 body-false intervals, and every
satisfied raw accepting run must exceed Q in a visited generator.
The root formula, clock alphabet Nat, raw rules and syntactic equality are fixed. -/
theorem no_fixed_palette_for_raw_runs (Q : Finset Nat)
    (p : Path Nat (ClosureState Nat Unit))
    (hfirst : p.firstState.generator = initial)
    (hp : p.accepting (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial))
    (hs : p.fullTrace.holds (Delayed.signal (Q.card + 1)) (Delayed.partition (Q.card + 1))
      (fun _ => 0) ⟨0, by simp [Delayed.partition_size]⟩) :
    ∃ s, Occurs s p ∧
      ¬ (Section3.TransitionForm.ofState s.generator).allClocks ⊆ (Q : Set Nat) := by
  have hr : Local.predicate (.plain (root Delayed.atom)) ∈ p.firstState.generator.locals := by
    rw [hfirst]
    rfl
  obtain ⟨s, hsp, hb⟩ := accepting_prefix_lower_bound Set.univ Set.univ initial
    (Delayed.signal (Q.card + 1)) (Delayed.partition (Q.card + 1)) Delayed.atom (Q.card + 1)
    p hp (fun _ => 0) ⟨0, by simp [Delayed.partition_size]⟩ hs hr (by
      rw [hfirst]
      simpa only [initial, Section3.StateForm.ready_ofLocal, Local.Ready, Predicate.Ready] using
        (root_ready (φ := Delayed.atom) (.atom _))) ∅
    (by simp [Carries]) (by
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

/-- Concrete refutation of the proposed formula-only palette claim for the
literal raw catalogue with full-trace satisfaction, rather than an empty-path argument. -/
theorem fixed_formula_counterexample (Q : Finset Nat) :
    (root Delayed.atom).MixedReady ∧
    (Delayed.signal (Q.card + 1)).StablePartition
      (root Delayed.atom) (Delayed.partition (Q.card + 1)) ∧
    (Delayed.signal (Q.card + 1)).Satisfies (root Delayed.atom)
      ⟨0, le_rfl, (Delayed.signal (Q.card + 1)).horizon_pos⟩ ∧
    (∃ p : Path Nat (ClosureState Nat Unit),
      p.firstState.generator = initial ∧
      p.run (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial) ∧
      p.accepting (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial) ∧
      p.fullTrace.holds (Delayed.signal (Q.card + 1)) (Delayed.partition (Q.card + 1))
        (fun _ => 0) ⟨0, by simp [Delayed.partition_size]⟩ ∧ RawGenerated.AllCertified p) ∧
    (∀ p : Path Nat (ClosureState Nat Unit),
      p.firstState.generator = initial →
      p.accepting (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial) →
      p.fullTrace.holds (Delayed.signal (Q.card + 1)) (Delayed.partition (Q.card + 1))
        (fun _ => 0) ⟨0, by simp [Delayed.partition_size]⟩ →
      ∃ s, Occurs s p ∧
        ¬ (Section3.TransitionForm.ofState s.generator).allClocks ⊆ (Q : Set Nat)) :=
  ⟨root_ready (.atom _), Delayed.partition_stable _, Delayed.initially_satisfied _,
    delayed_raw_accepting_exists _, no_fixed_palette_for_raw_runs Q⟩

omit [Infinite Clock] in
/-- Every visited generator is anchored literally in its raw closure. -/
private theorem occurs_closure (X : Set Var) (Xc : Set Clock)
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

/-- The obstruction applies to actual closure-state clock support as well,
so restricting only the state forms to Q cannot rescue the construction. -/
theorem no_fixed_palette_for_state_forms (Q : Finset Nat)
    (p : Path Nat (ClosureState Nat Unit)) (hfirst : p.firstState.generator = initial)
    (hp : p.accepting (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial))
    (hs : p.fullTrace.holds (Delayed.signal (Q.card + 1)) (Delayed.partition (Q.card + 1))
      (fun _ => 0) ⟨0, by simp [Delayed.partition_size]⟩) :
    ∃ s, Occurs s p ∧ ¬ s.form.allClocks ⊆ (Q : Set Nat) := by
  obtain ⟨s, hsp, hbad⟩ := no_fixed_palette_for_raw_runs Q p hfirst hp hs
  refine ⟨s, hsp, fun hsub => hbad ?_⟩
  exact (subsumed_allClocks (occurs_closure _ _ _ p hp.1 s hsp).extension).trans hsub

end STLTableau.Section3.RawAccumulation
