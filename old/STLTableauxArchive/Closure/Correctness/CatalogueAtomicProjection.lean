import STLTableaux.Closure.Correctness.ClosureSoundness

namespace STLTableau.Section3.TransitionForm
variable {Clock Var : Type*}

theorem atomicProjection_holds {Φ : TransitionForm Clock Var}
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    (h : Φ.holds σ P α k) : Φ.atomicProjection.holds σ P α k :=
  ⟨⟨h.1.1, fun l hl => h.1.2 l hl.1⟩, h.2⟩

end STLTableau.Section3.TransitionForm

namespace STLTableau.Section3.ClosureCatalogue
variable {Clock Var : Type*}

/-- Theorem 4.14, with the local catalogue obligations explicit.
The proof reconstructs each removed predicate by strictly decreasing
complexity, while retaining the entire next part of the atomic projection. -/
theorem closed_holds_of_atomicProjection (E : ClosureCatalogue Clock Var)
    {Φ : TransitionForm Clock Var} (hc : E.IsClosed Φ)
    (hadmit : ∀ p, Local.predicate p ∈ Φ.current.locals → E.Admitted p)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) (hk : k.1 < P.size)
    (hinv : ∀ p, Local.predicate p ∈ Φ.current.locals →
      p.Invariant σ P (Φ.current.resets.apply α) k hk)
    (hs : Φ.atomicProjection.holds σ P α k) : Φ.holds σ P α k := by
  classical
  have hpSat : ∀ p : Predicate Clock Var, Local.predicate p ∈ Φ.current.locals →
      p.holds σ (P.interval ⟨k.1, hk⟩) (Φ.current.resets.apply α) := by
    intro p
    induction p using (measure Predicate.complexity).wf.induction with
    | h p ih =>
        intro hp
        by_cases ha : p.IsAtomic
        · have h := hs.1.2 (.predicate p) ⟨hp, ha⟩
          simpa only [Local.holds, Local.toJudgement, Judgement.holds, dif_pos hk,
        TransitionForm.atomicProjection, TransitionForm.restrictCurrent] using h
        · rcases hc p hp with hn | ⟨B, hB, hsub⟩
          · exact (hn (E.branch_exists p (hadmit p hp) ha Φ.current.resets)).elim
          · have hsmall : (Φ.restrictCurrent (fun l => l ∈ B.current.locals)).holds σ P α k := by
              refine ⟨⟨hs.1.1, ?_⟩, hs.2⟩
              intro l hl
              rcases hl with ⟨hlΦ, hlB⟩
              cases l with
              | terminal => exact hs.1.2 .terminal ⟨hlΦ, trivial⟩
              | marker m => exact hs.1.2 (.marker m) ⟨hlΦ, trivial⟩
              | predicate q =>
                  have hq := ih q (E.branch_reduced hB q hlB) hlΦ
                  simpa only [Local.holds, Local.toJudgement, Judgement.holds, dif_pos hk,
        TransitionForm.atomicProjection, TransitionForm.restrictCurrent] using hq
            have hsB := (hsub.restrictTarget (fun l => l ∈ B.current.locals)
              (fun _ h => h)).sound σ P α k hsmall
            exact E.branch_sound hB σ P α k hk (hinv p hp) hsB
  refine ⟨⟨hs.1.1, ?_⟩, hs.2⟩
  intro l hl
  cases l with
  | terminal => exact hs.1.2 .terminal ⟨hl, trivial⟩
  | marker m => exact hs.1.2 (.marker m) ⟨hl, trivial⟩
  | predicate p =>
      simpa only [Local.holds, Local.toJudgement, Judgement.holds, dif_pos hk,
        TransitionForm.atomicProjection, TransitionForm.restrictCurrent] using hpSat p hl

theorem closed_atomicProjection_iff (E : ClosureCatalogue Clock Var)
    {Φ : TransitionForm Clock Var} (hc : E.IsClosed Φ)
    (hadmit : ∀ p, Local.predicate p ∈ Φ.current.locals → E.Admitted p)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) (hk : k.1 < P.size)
    (hinv : ∀ p, Local.predicate p ∈ Φ.current.locals →
      p.Invariant σ P (Φ.current.resets.apply α) k hk) :
    Φ.atomicProjection.holds σ P α k ↔ Φ.holds σ P α k :=
  ⟨E.closed_holds_of_atomicProjection hc hadmit σ P α k hk hinv,
    TransitionForm.atomicProjection_holds⟩

end STLTableau.Section3.ClosureCatalogue
