import STLTableauxArchive.Automata.Translation.Support.InitialClockSupport

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var State : Type*}

theorem closed_initial_guardsHold (T : Tableau Clock Var State)
    (F : Section3.TransitionForm Clock Var) (hf : F.freeClocks = ∅)
    (v : T.HAVar → ℝ) : T.guardsHold (JudgementTableau.incoming F) v := by
  intro g hg
  have hn := closed_initial_guards_empty F hf
  change g ∈ F.current.guards at hg
  rw [hn] at hg
  exact hg.elim

/-- Arbitrary real pre-reset values match every nonnegative tableau valuation
after reset, on precisely the clocks read by the remaining judgement. -/
theorem closed_initial_body_clock_agreement (T : Tableau Clock Var State)
    (F : Section3.TransitionForm Clock Var) (hf : F.freeClocks = ∅)
    (v : T.HAVar → ℝ) (α : ClockValuation Clock) (c : T.clocks)
    (hc : c.val ∈ F.bodyFreeClocks) :
    T.initialReset F.current.resets v (.inr (.inl c)) =
      (F.current.resets.apply α c.val : ℝ) := by
  obtain ⟨a, ha⟩ := closed_initial_body_reset F hf hc
  simp only [Tableau.initialReset, Tableau.reset, ClockResetSet.apply, ha]

theorem closed_initial_body_nonnegative (T : Tableau Clock Var State)
    (F : Section3.TransitionForm Clock Var) (hf : F.freeClocks = ∅)
    (v : T.HAVar → ℝ) (c : T.clocks) (hc : c.val ∈ F.bodyFreeClocks) :
    0 ≤ T.initialReset F.current.resets v (.inr (.inl c)) := by
  rw [closed_initial_body_clock_agreement T F hf v (fun _ => 0) c hc]
  exact (F.current.resets.apply (fun _ => 0) c.val).coe_nonneg

end STLTableau.Section4.Finiteness
