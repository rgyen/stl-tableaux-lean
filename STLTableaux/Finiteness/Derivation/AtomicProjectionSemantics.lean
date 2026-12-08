import STLTableaux.Closure.Correctness.FaithfulClosureSoundness
import STLTableaux.Finiteness.Derivation.DerivationNormalizationSoundness
import STLTableaux.Finiteness.Derivation.DerivationNumeric
import STLTableaux.Finiteness.Correctness.JudgementTableauSoundness

/-! Non-predicate semantics of the atomic projection. -/
namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

theorem atomicProjection_nonPredicate_iff (F : Section3.TransitionForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    F.atomicProjection.nonPredicateHolds σ P α k ↔ F.nonPredicateHolds σ P α k := by
  constructor
  · intro h
    refine ⟨⟨h.1.1,?_⟩,h.2⟩
    intro l hl
    cases l with
    | terminal => exact h.1.2 .terminal ⟨hl,trivial⟩
    | marker m => exact h.1.2 (.marker m) ⟨hl,trivial⟩
    | predicate p => trivial
  · intro h
    exact ⟨⟨h.1.1,fun l hl => h.1.2 l hl.1⟩,h.2⟩

end STLTableau.Section4.Finiteness
