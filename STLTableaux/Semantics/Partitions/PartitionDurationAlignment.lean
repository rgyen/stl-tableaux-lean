import STLTableaux.Semantics.Partitions.PartitionFirstBoundary

namespace STLTableau.IntervalPartition

/-- No nonempty piece of a partition of a half-open domain extends past
the domain's right endpoint, regardless of its boundary markers. -/
theorem right_le_domain_right {L R : ℝ} (P : IntervalPartition (Set.Ico L R))
    (i : Fin P.size) : (P.interval i).right ≤ R := by
  obtain ⟨x, hx⟩ := P.nonempty i
  have hxD : x ∈ Set.Ico L R := by
    rw [← P.covers]
    exact Set.mem_iUnion.mpr ⟨i, hx⟩
  by_contra hn
  obtain ⟨y, hRy, hyr⟩ := exists_between (lt_of_not_ge hn)
  have hy : y ∈ (P.interval i).carrier :=
    ⟨Or.inl ((MarkedInterval.left_le_of_mem hx).trans_lt (hxD.2.trans hRy)), Or.inl hyr⟩
  have hyD : y ∈ Set.Ico L R := by
    rw [← P.covers]
    exact Set.mem_iUnion.mpr ⟨i, hy⟩
  exact (not_lt_of_ge hRy.le) hyD.2

theorem last_right_eq_domain_right {L R : ℝ} (P : IntervalPartition (Set.Ico L R))
    (i : Fin P.size) (hlast : i.val + 1 = P.size) : (P.interval i).right = R := by
  obtain ⟨x, hx⟩ := P.nonempty i
  have hxD : x ∈ Set.Ico L R := by
    rw [← P.covers]
    exact Set.mem_iUnion.mpr ⟨i, hx⟩
  apply le_antisymm
  · exact P.right_le_domain_right i
  · by_contra hn
    obtain ⟨y, hry, hyR⟩ := exists_between (lt_of_not_ge hn)
    have hxy : x < y := (MarkedInterval.le_right_of_mem hx).trans_lt hry
    have hy := P.mem_last_of_le i hlast hx ⟨hxD.1.trans hxy.le, hyR⟩ hxy.le
    exact (not_lt_of_ge (MarkedInterval.le_right_of_mem hy)) hry

end STLTableau.IntervalPartition
