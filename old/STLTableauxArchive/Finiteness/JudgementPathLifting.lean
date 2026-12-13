import STLTableaux.Finiteness.Correctness.JudgementTableau

/-! Project generator paths along inclusion of admission relations, and lift
judgement paths back to generator pairs for the same relation. -/
namespace STLTableau.Section4.Finiteness.JudgementTableau
variable {Clock Var : Type*}

/-- Original edges are retained from a syntactic inclusion of closure relations,
not from any assumed implication between recognition semantics. -/
theorem edge_forward (X : Set Var) (Q : Set Clock) (root : Section3.StateForm Clock Var)
    (C R : Section3.StateForm Clock Var → Section3.TransitionForm Clock Var → Prop)
    (hinc : ∀ N F, C N F → R N F) (s t : ClosureState Clock Var) (e : EdgeLabel Clock)
    (h : (s,e,t) ∈ (Generated.tableau X Q root C).edges) :
    (s.form,e,t.form) ∈ (tableau X Q root R).edges :=
  ⟨⟨s.generator,hinc _ _ h.1⟩,⟨t.generator,hinc _ _ h.2.1⟩,
    t.generator,h.2.2.1,hinc _ _ h.2.1,h.2.2.2⟩

theorem valid_forward (X : Set Var) (Q : Set Clock) (root : Section3.StateForm Clock Var)
    (C R : Section3.StateForm Clock Var → Section3.TransitionForm Clock Var → Prop)
    (hinc : ∀ N F, C N F → R N F) (p : Path Clock (ClosureState Clock Var))
    (hp : p.valid (Generated.tableau X Q root C)) :
    (forgetGenerator p).valid (tableau X Q root R) := by
  induction p with
  | last e s => exact ⟨s.generator,hinc _ _ hp⟩
  | step e s t ih =>
    refine ⟨⟨s.generator,hinc _ _ hp.1⟩,ih hp.2.1,?_⟩
    rw [first_state,first_incoming]
    exact edge_forward X Q root C R hinc s t.firstState t.firstIncoming hp.2.2

theorem run_forward (X : Set Var) (Q : Set Clock) (root : Section3.StateForm Clock Var)
    (C R : Section3.StateForm Clock Var → Section3.TransitionForm Clock Var → Prop)
    (hinc : ∀ N F, C N F → R N F) (p : Path Clock (ClosureState Clock Var))
    (hp : p.run (Generated.tableau X Q root C)) :
    (forgetGenerator p).run (tableau X Q root R) := by
  refine ⟨valid_forward X Q root C R hinc p hp.1,?_⟩
  rw [first_state,first_incoming]
  have hr := hinc _ _ hp.2.1
  rw [hp.2.2.1] at hr
  exact ⟨hr,hp.2.2.2⟩

theorem accepting_forward (X : Set Var) (Q : Set Clock) (root : Section3.StateForm Clock Var)
    (C R : Section3.StateForm Clock Var → Section3.TransitionForm Clock Var → Prop)
    (hinc : ∀ N F, C N F → R N F) (p : Path Clock (ClosureState Clock Var))
    (hp : p.accepting (Generated.tableau X Q root C)) :
    (forgetGenerator p).accepting (tableau X Q root R) := by
  refine ⟨valid_forward X Q root C R hinc p hp.1,?_⟩
  change (forgetGenerator p).lastState.nextPart = none
  rw [last_state]
  exact hp.2

/-- The same single mapped accepting run works for every initial valuation. -/
theorem recognizes_forward (X : Set Var) (Q : Set Clock) (root : Section3.StateForm Clock Var)
    (C R : Section3.StateForm Clock Var → Section3.TransitionForm Clock Var → Prop)
    (hinc : ∀ N F, C N F → R N F) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) :
    (Generated.tableau X Q root C).recognizes Generated.labels_finite σ P →
      (tableau X Q root R).recognizes labels_finite σ P := by
  rintro ⟨p,hr,ha,hs⟩
  refine ⟨forgetGenerator p,run_forward X Q root C R hinc p hr,
    accepting_forward X Q root C R hinc p ha,?_⟩
  intro α
  change ((forgetGenerator p).trace labels labels_finite).holds σ P α ⟨0,by omega⟩
  rw [ordinary_trace_forward]
  exact hs α

theorem exists_generator_lift_valid
    (X : Set Var) (Q : Set Clock) (root : Section3.StateForm Clock Var)
    (R : Section3.StateForm Clock Var → Section3.TransitionForm Clock Var → Prop)
    (p : Path Clock (Section3.TransitionForm Clock Var))
    (hp : p.valid (tableau X Q root R))
    (N : Section3.StateForm Clock Var) (hN : R N p.firstState) :
    ∃ q : Path Clock (ClosureState Clock Var),
      q.valid (Generated.tableau X Q root R) ∧
      q.firstState.generator = N ∧ forgetGenerator q = p := by
  induction p generalizing N with
  | last incoming F => exact ⟨.last incoming ⟨F, N⟩, hN, rfl, rfl⟩
  | step incoming F p ih =>
    obtain ⟨_, hp, _, _, M, hnext, hM, hlabel⟩ := hp
    obtain ⟨q, hq, hgen, heq⟩ := ih hp M hM
    have hform : q.firstState.form = p.firstState := by
      rw [← first_state, heq]
    have hin : q.firstIncoming = p.firstIncoming := by
      rw [← first_incoming, heq]
    refine ⟨.step incoming ⟨F, N⟩ q, ⟨hN, hq, ?_⟩, rfl, ?_⟩
    · refine ⟨hN, ?_, ?_, ?_⟩
      · simpa only [hgen, hform] using hM
      · simpa only [hgen] using hnext
      · simpa only [hin, ClosureState.incoming, hform, JudgementTableau.incoming] using hlabel
    · exact congrArg (Path.step incoming F) heq

/-- Every accepting run can recover its generator-pair representation.
All incoming labels, states' forms and trace positions remain identical. -/
theorem exists_generator_lift_accepting_run
    (X : Set Var) (Q : Set Clock) (root : Section3.StateForm Clock Var)
    (R : Section3.StateForm Clock Var → Section3.TransitionForm Clock Var → Prop)
    (p : Path Clock (Section3.TransitionForm Clock Var))
    (hr : p.run (tableau X Q root R)) (ha : p.accepting (tableau X Q root R)) :
    ∃ q : Path Clock (ClosureState Clock Var),
      q.run (Generated.tableau X Q root R) ∧
      q.accepting (Generated.tableau X Q root R) ∧
      forgetGenerator q = p ∧
      q.trace Generated.labels Generated.labels_finite = p.trace labels labels_finite := by
  obtain ⟨q, hq, hgen, heq⟩ := exists_generator_lift_valid X Q root R p hr.1 root hr.2.1
  have hform : q.firstState.form = p.firstState := by rw [← first_state, heq]
  have hin : q.firstIncoming = p.firstIncoming := by rw [← first_incoming, heq]
  refine ⟨q, ⟨hq, ?_⟩, ⟨hq, ?_⟩, heq, ?_⟩
  · refine ⟨?_, hgen, ?_⟩
    · simpa only [hgen, hform] using hr.2.1
    · simpa only [hin, ClosureState.incoming, hform, incoming] using hr.2.2
  · change q.lastState.form.nextPart = none
    rw [← last_state, heq]
    exact ha.2
  · rw [← ordinary_trace_forward, heq]

/-- Forgetting the generator alone changes neither accepting traces nor
recognition on any fixed partition. The admission relation is unchanged. -/
theorem recognizes_iff_generator_pairs
    (X : Set Var) (Q : Set Clock) (root : Section3.StateForm Clock Var)
    (R : Section3.StateForm Clock Var → Section3.TransitionForm Clock Var → Prop)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) :
    (tableau X Q root R).recognizes labels_finite σ P ↔
      (Generated.tableau X Q root R).recognizes Generated.labels_finite σ P := by
  constructor
  · rintro ⟨p, hr, ha, hs⟩
    obtain ⟨q, hqr, hqa, _, htrace⟩ := exists_generator_lift_accepting_run X Q root R p hr ha
    refine ⟨q, hqr, hqa, ?_⟩
    change ∀ α, (q.trace Generated.labels Generated.labels_finite).holds σ P α ⟨0, by omega⟩
    rw [htrace]
    exact hs
  · exact recognizes_forward X Q root R R (fun _ _ h => h) σ P

end STLTableau.Section4.Finiteness.JudgementTableau
