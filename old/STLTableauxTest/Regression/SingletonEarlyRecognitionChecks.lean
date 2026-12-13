import STLTableauxArchive.Semantics.Partitions.PointSuffixPartition

open STLTableau

/-- Early completion preserves every old singleton and flow piece verbatim. -/
example {L R S : ℝ} (P : IntervalPartition (Set.Ico L R))
    (hLR : L ≤ R) (hRS : R < S) (hright : ∀ i, (P.interval i).right ≤ R)
    (i : Fin P.size) (t : ℝ) (hi : P.interval i = ⟨t, t, ●, ●⟩) :
    (P.appendPointSuffix hLR hRS hright).interval
      ⟨i.val, by change i.val < P.size + 2; omega⟩ = ⟨t, t, ●, ●⟩ := by
  rw [IntervalPartition.appendPointSuffix_old, hi]

/-- The unexecuted suffix is geometric coverage, not a new trace frame. -/
example {L R S : ℝ} (P : IntervalPartition (Set.Ico L R))
    (hLR : L ≤ R) (hRS : R < S) (hright : ∀ i, (P.interval i).right ≤ R) :
    ((P.appendPointSuffix hLR hRS hright).interval
      ⟨P.size + 1, by change P.size + 1 < P.size + 2; omega⟩).carrier = Set.Ioo R S := by
  rw [IntervalPartition.appendPointSuffix_suffix]
  exact MarkedInterval.carrier_eq _
