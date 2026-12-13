import STLTableaux.Automata.Recognition.RealClockTrace

/-! Real-valued reset and elapse schedules for declared and undeclared clocks. -/
namespace STLTableau.Section4.Tableau
variable {Clock Var State : Type*} (T : Tableau Clock Var State)

/-- Extend initial declared coordinates only. Subsequent values are computed
by the very same reset/elapse recurrence on every clock. -/
noncomputable def realClockSchedule (incoming : ℕ → EdgeLabel Clock)
    (duration : ℕ → NNReal) (v : T.HAVar → ℝ) : ℕ → Clock → ℝ := by
  classical
  exact Nat.rec (fun c => if hc : c ∈ T.clocks then v (.inr (.inl ⟨c, hc⟩)) else 0)
    (fun i ν c => Trace.realReset (incoming i).resets ν c + duration i)

theorem realClockSchedule_zero (incoming : ℕ → EdgeLabel Clock)
    (duration : ℕ → NNReal) (v : T.HAVar → ℝ) (c : T.clocks) :
    T.realClockSchedule incoming duration v 0 c.val = v (.inr (.inl c)) := by
  simp [realClockSchedule, c.property]

theorem realClockSchedule_succ (incoming : ℕ → EdgeLabel Clock)
    (duration : ℕ → NNReal) (v : T.HAVar → ℝ) (i : ℕ) :
    T.realClockSchedule incoming duration v (i + 1) = fun c =>
      Trace.realReset (incoming i).resets (T.realClockSchedule incoming duration v i) c +
        duration i := rfl

/-- Actual reset and flow equations imply agreement at every declared clock.
The recurrence is required only before the last frame. -/
theorem realClockSchedule_agrees (n : ℕ) (incoming : ℕ → EdgeLabel Clock)
    (duration : ℕ → NNReal) (v : ℕ → T.HAVar → ℝ)
    (hstep : ∀ i < n, ∀ c : T.clocks,
      v (i + 1) (.inr (.inl c)) =
        T.reset (incoming i).resets (v i) (.inr (.inl c)) + duration i)
    (i : ℕ) (hi : i ≤ n) (c : T.clocks) :
    T.realClockSchedule incoming duration (v 0) i c.val = v i (.inr (.inl c)) := by
  induction i with
  | zero => exact T.realClockSchedule_zero incoming duration (v 0) c
  | succ i ih =>
    rw [T.realClockSchedule_succ, hstep i (by omega) c]
    change Trace.realReset (incoming i).resets
      (T.realClockSchedule incoming duration (v 0) i) c.val + _ = _
    cases hr : (incoming i).resets.value c.val with
    | none => simp only [Trace.realReset, reset, hr]; rw [ih (by omega)]
    | some a => simp only [Trace.realReset, reset, hr]

/-- Guard checks use the same actual incoming coordinates as the recurrence.
In particular, this result does not choose a new valuation for each guard. -/
theorem realClockSchedule_guards (n : ℕ) (incoming : ℕ → EdgeLabel Clock)
    (duration : ℕ → NNReal) (v : ℕ → T.HAVar → ℝ)
    (hstep : ∀ i < n, ∀ c : T.clocks,
      v (i + 1) (.inr (.inl c)) =
        T.reset (incoming i).resets (v i) (.inr (.inl c)) + duration i)
    (hg : ∀ i ≤ n, T.guardsHold (incoming i) (v i))
    (i : ℕ) (hi : i ≤ n) :
    ∀ g ∈ (incoming i).guards, realComparison g.relation
      (T.realClockSchedule incoming duration (v 0) i g.clock) g.bound := by
  intro g hmem
  obtain ⟨hc, hcmp⟩ := hg i hi g hmem
  rw [T.realClockSchedule_agrees n incoming duration v hstep i hi ⟨g.clock, hc⟩]
  exact hcmp

end STLTableau.Section4.Tableau
