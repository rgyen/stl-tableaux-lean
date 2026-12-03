import STLTableaux.Semantics.Partitions.PartitionDurationAlignment

namespace STLTableau.IntervalPartition

theorem no_first_two_zero_durations {Var : Type*} (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (hn : 2 ≤ P.size)
    (h₀ : Judgement.duration P ⟨0, by omega⟩ = 0)
    (h₁ : Judgement.duration P ⟨1, by omega⟩ = 0) : False := by
  have z₀ := congrArg (fun x : NNReal => (x : ℝ)) h₀
  have z₁ := congrArg (fun x : NNReal => (x : ℝ)) h₁
  change (P.interval ⟨0, by omega⟩).right - (P.interval ⟨0, by omega⟩).left = 0 at z₀
  change (P.interval ⟨1, by omega⟩).right - (P.interval ⟨1, by omega⟩).left = 0 at z₁
  exact P.adjacent_not_both_zero_width ⟨0, by omega⟩ (by change 1 < P.size; omega)
    (sub_eq_zero.mp z₀) (sub_eq_zero.mp z₁)

end STLTableau.IntervalPartition

namespace STLTableau.IntervalPartition

theorem zero_zero_one_no_alignment {Var : Type*} (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (hlen : 3 ≤ P.size + 1)
    (hd : ∀ (i : Fin 3) (hi : i.val + 1 < 3),
      (([0, 0, 1] : List NNReal)[i.val] : ℝ) =
        Judgement.duration P ⟨i.val, by have := i.isLt; omega⟩) : False := by
  have h₀ := hd ⟨0, by decide⟩ (by decide)
  have h₁ := hd ⟨1, by decide⟩ (by decide)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, NNReal.coe_zero] at h₀ h₁
  apply no_first_two_zero_durations σ P (by omega)
  · exact_mod_cast h₀.symm
  · exact_mod_cast h₁.symm

end STLTableau.IntervalPartition

#print axioms STLTableau.IntervalPartition.zero_zero_one_no_alignment
