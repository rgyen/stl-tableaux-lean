import STLTableaux.Semantics.Partitions.SingletonBoundaryPartition

namespace STLTableau.IntervalPartition
variable {L R τ : ℝ}

/-- Complete the visited boundary data. The suffix inherits the marker at
the cut, so it starts open after a final singleton. -/
theorem completeVisitBounds {n : ℕ} (b : Fin (n+1) → ℝ) (hb : Monotone b)
    (m : Fin (n+1) → Marker) (hz : SingletonCompatible b m)
    (hf : m 0 = ●) (he : b (Fin.last n) = τ → m (Fin.last n) = ●)
    (hcut : b (Fin.last n) ≤ τ) :
    ∃ (Q : IntervalPartition (Set.Ico (b 0) τ)) (hn : n ≤ Q.size),
      (∀ i : Fin n, Q.interval ⟨i.val, i.isLt.trans_le hn⟩ = markedBoundaryPiece b m i) ∧
      (b (Fin.last n) = τ → Q.size = n) ∧
      (b (Fin.last n) < τ → ∃ hj : n < Q.size, Q.size = n+1 ∧
        Q.interval ⟨n,hj⟩ = ⟨b (Fin.last n), τ, m (Fin.last n), ○⟩) := by
  rcases lt_or_eq_of_le hcut with hlt | atHorizon
  · let t : Fin (n+2) → ℝ := Fin.snoc b τ
    let marks : Fin (n+2) → Marker := Fin.snoc m ●
    have mon : Monotone t := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change t (Fin.last n).castSucc ≤ t (Fin.last (n+1))
        simpa only [t, Fin.snoc_castSucc, Fin.snoc_last] using hlt.le
      · change t j.castSucc.castSucc ≤ t j.succ.castSucc
        simpa only [t, Fin.snoc_castSucc] using hb (Fin.castSucc_lt_succ (i := j)).le
    have compat : SingletonCompatible t marks := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change t (Fin.last n).castSucc = t (Fin.last (n+1)) → _
        simp only [t, Fin.snoc_castSucc, Fin.snoc_last]
        exact fun eq => (hlt.ne eq).elim
      · change t j.castSucc.castSucc = t j.succ.castSucc →
          marks j.castSucc.castSucc = ● ∧ marks j.succ.castSucc = ○
        simp only [t, marks, Fin.snoc_castSucc]
        exact hz j
    have first : marks 0 = ● := by
      change marks (0 : Fin (n+1)).castSucc = ●
      simpa only [marks, Fin.snoc_castSucc] using hf
    have last : marks (Fin.last (n+1)) = ● := Fin.snoc_last _ _
    let R := ofSingletonBoundaries t mon marks compat first last
    let Q : IntervalPartition (Set.Ico (b 0) τ) := { R with
      covers := by
        rw [R.covers]
        change Set.Ico (t (0 : Fin (n+1)).castSucc) (t (Fin.last (n+1))) = _
        simp only [t, Fin.snoc_castSucc, Fin.snoc_last] }
    refine ⟨Q, Nat.le_succ n, ?_, fun h => (hlt.ne h).elim, fun _ => ⟨Nat.lt_succ_self n,rfl,?_⟩⟩
    · intro i
      change (⟨t i.castSucc.castSucc, t i.succ.castSucc, marks i.castSucc.castSucc,
        (marks i.succ.castSucc).complement⟩ : MarkedInterval) = markedBoundaryPiece b m i
      simp only [t, marks, Fin.snoc_castSucc]
      rfl
    · change (⟨t (Fin.last n).castSucc, t (Fin.last (n+1)), marks (Fin.last n).castSucc,
        (marks (Fin.last (n+1))).complement⟩ : MarkedInterval) = _
      simp [t, marks, Marker.complement]
  · subst τ
    exact ⟨ofSingletonBoundaries b hb m hz hf (he rfl), le_rfl, fun _ => rfl,
      fun _ => rfl, fun h => (lt_irrefl _ h).elim⟩

end STLTableau.IntervalPartition
