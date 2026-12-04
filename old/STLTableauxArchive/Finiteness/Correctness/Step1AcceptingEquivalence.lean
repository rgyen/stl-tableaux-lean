import STLTableaux.Finiteness.Derivation.AtomicProjectionSemantics

/-! Projection of a full judgement trace to its atomic trace. -/
namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]

omit [DecidableEq Clock] [Infinite Clock] in
 theorem judgement_atomic_trace_of_fullTrace
    (p : Path Clock (Section3.TransitionForm Clock Var))
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (hs : (JudgementTableau.fullTrace p).holds σ P α k) :
    (p.trace JudgementTableau.labels JudgementTableau.labels_finite).holds σ P α k := by
  induction p generalizing α k with
  | last e F => exact ⟨hs.1,fun l hl => hs.2 l hl.1⟩
  | step e F t ih =>
    refine ⟨⟨hs.1.1,fun l hl => hs.1.2 l hl.1⟩,?_⟩
    change _ ∧ (if hk : k.1 < P.size then _ else False) at hs
    by_cases hk : k.1 < P.size
    · simp only [dif_pos hk] at hs ⊢
      exact ih _ _ hs.2
    · simpa only [dif_neg hk] using hs.2

end STLTableau.Section4.Finiteness
