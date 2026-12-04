import STLTableaux.Finiteness.Correctness.JudgementTableauSoundness

namespace STLTableau.Section4.Finiteness.JudgementTableau
open Section3
variable {Clock Var : Type*}

/-- Recognition soundness for the root `[φ]` under the local rule laws. -/
theorem formula_of_recognizes
    (R : Section3.StateForm Clock Var → Section3.TransitionForm Clock Var → Prop)
    (laws : LocalLaws R) (X : Set Var) (Q : Set Clock) (φ : Formula Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (hs : (tableau X Q (Section3.StateForm.ofLocal (.predicate (.plain φ))) R).recognizes
      labels_finite σ P) : σ.Satisfies φ ⟨0,le_rfl,σ.horizon_pos⟩ := by
  obtain ⟨p,hr,ha,htrace⟩ := hs
  let α : ClockValuation Clock := fun _ => 0
  have hi : (Section3.StateForm.ofLocal (.predicate (.plain φ))).EvaluatedNumeric
      σ P α ⟨0,by omega⟩ := by
    intro l hl
    have he : l = .predicate (.plain φ) := hl
    subst l
    intro hk
    trivial
  have hroot := (fullTrace_and_root_of_accepting_run R laws X Q _ p hr ha σ P α
    ⟨0,by omega⟩ hi (htrace α)).2.2
  have hplain := hroot.2 (.predicate (.plain φ)) (by simp [Section3.StateForm.ofLocal])
  have hk := Generated.partition_size_pos σ P
  change (if h : 0 < P.size then _ else False) at hplain
  simp only [dif_pos hk] at hplain
  exact hplain ⟨0,le_rfl,σ.horizon_pos⟩ (Generated.zero_mem_first_interval σ P)

end STLTableau.Section4.Finiteness.JudgementTableau
