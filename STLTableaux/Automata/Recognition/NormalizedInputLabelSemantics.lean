import STLTableaux.ModelChecking.Preprocessing.NormalizedInputPreservation
import STLTableaux.Automata.Translation.InitialTerminalSupport
import STLTableaux.Automata.Recognition.ExecutionFlowPartition

/-! Exact local-label obligations after checking the normalized input grammar.
These results isolate marker/terminal alignment; they do not assume that such
an alignment exists for every raw execution path. -/
namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var State : Type*}

theorem normalizedReady_atomic_cases {p : Predicate Clock Var}
    (hp : predicateNormalizedReady p) (ha : p.IsAtomic) :
    p = .plain .truth ∨ ∃ a, p = .plain (.atom a) := by
  cases p with
  | upper => exact ha.elim
  | bounded => exact ha.elim
  | plain φ =>
    cases φ with
    | truth => exact Or.inl rfl
    | atom a => exact Or.inr ⟨a, rfl⟩
    | neg φ =>
      cases φ <;> simp only [Predicate.IsAtomic] at ha
      exact (Formula.not_normalizedReady_falsity hp).elim
    | and => exact ha.elim
    | «until» => exact ha.elim

/-- On a nonterminal partition position, all labels reduce exactly to marker
agreement and pointwise numerical atoms. True contributes no condition. -/
theorem normalizedReady_labels_hold_iff (T : Tableau Clock Var State) (s : State)
    (hs : ∀ l ∈ T.label s, l.NormalizedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hk : k.val < P.size) :
    (∀ l ∈ T.label s, l.holds σ P α k) ↔
      Local.terminal ∉ T.label s ∧
      (∀ m, Local.marker m ∈ T.label s → (P.interval ⟨k.val, hk⟩).leftBoundary = m) ∧
      (∀ a, Local.predicate (.plain (.atom a)) ∈ T.label s →
        ∀ t : σ.Time, t.val ∈ (P.interval ⟨k.val, hk⟩).carrier → a.Holds (σ.value t)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro ht
      have he : k.val = P.size := h .terminal ht
      omega
    · intro m hm
      simpa only [Local.holds, Local.toJudgement, Section3.Judgement.holds, dif_pos hk]
        using h (.marker m) hm
    · intro a ha
      simpa only [Local.holds, Local.toJudgement, Section3.Judgement.holds, dif_pos hk,
        Predicate.holds, predicateSatisfies, FiniteSignal.Satisfies, MarkedInterval.mem_carrier]
        using h (.predicate (.plain (.atom a))) ha
  · rintro ⟨hn, hm, ha⟩ l hl
    cases l with
    | terminal => exact (hn hl).elim
    | marker m =>
      simpa only [Local.holds, Local.toJudgement, Section3.Judgement.holds, dif_pos hk]
        using hm m hl
    | predicate p =>
      rcases normalizedReady_atomic_cases (hs _ hl) (T.label_atomic _ _ hl) with he | ⟨a, he⟩
      · subst p
        simp only [Local.holds, Local.toJudgement, Section3.Judgement.holds, dif_pos hk,
          Predicate.holds, predicateSatisfies, FiniteSignal.Satisfies, implies_true]
      · subst p
        simpa only [Local.holds, Local.toJudgement, Section3.Judgement.holds, dif_pos hk,
          Predicate.holds, predicateSatisfies, FiniteSignal.Satisfies, MarkedInterval.mem_carrier]
          using ha a hl

end STLTableau.Section4.Finiteness
