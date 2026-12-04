/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.Derivation.DerivationRelation
import STLTableauxArchive.Finiteness.Correctness.Step1AcceptingEquivalence

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]

 theorem formula_of_satisfied_derives_run
    (X : Set Var) (Q : Set Clock) (φ : Formula Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (p : Path Clock (Section3.TransitionForm Clock Var))
    (hr : p.run (JudgementTableau.tableau X Q
      (Section3.StateForm.ofLocal (.predicate (.plain φ))) Derives))
    (ha : p.accepting (JudgementTableau.tableau X Q
      (Section3.StateForm.ofLocal (.predicate (.plain φ))) Derives))
    (hs : (JudgementTableau.fullTrace p).holds σ P α ⟨0,by omega⟩) :
    σ.Satisfies φ ⟨0,le_rfl,σ.horizon_pos⟩ := by
  have hi : (Section3.StateForm.ofLocal (.predicate (.plain φ))).EvaluatedNumeric
      σ P α ⟨0,by omega⟩ := by
    intro l hl
    have he : l = .predicate (.plain φ) := hl
    subst l
    intro hk
    trivial
  have hroot := (derives_fullTrace_and_root X Q _ p hr ha σ P α ⟨0,by omega⟩ hi
    (judgement_atomic_trace_of_fullTrace p σ P α _ hs)).2.2
  have hplain := hroot.2 (.predicate (.plain φ)) (by simp [Section3.StateForm.ofLocal])
  have hk := Generated.partition_size_pos σ P
  change (if h : 0 < P.size then _ else False) at hplain
  simp only [dif_pos hk] at hplain
  exact hplain ⟨0,le_rfl,σ.horizon_pos⟩ (Generated.zero_mem_first_interval σ P)

end STLTableau.Section4.Finiteness
