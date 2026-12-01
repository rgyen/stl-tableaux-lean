import STLTableaux.Closure.Catalogue.FaithfulContextualFreshBranch

/-! Transition form of an expansion branch under the source resets. -/
namespace STLTableau.Section3.TransitionForm
variable {Clock Var : Type*}

/-- Lemma 4.13 (transition-form existence) for fixed compatible representatives. -/
theorem tnf_exists_of_compatible (Φ F : TransitionForm Clock Var)
    (hg : F.current.guards = ∅)
    (hc : Φ.UnionCompatible (F.underReset Φ.current.resets)) :
    ∃ U : TransitionForm Clock Var,
      SyntacticallySubsumed Φ U ∧
      SyntacticallySubsumed (F.underReset Φ.current.resets) U ∧
      ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
        (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P),
        U.holds σ P α k ↔
          Φ.holds σ P α k ∧ F.holds σ P (Φ.current.resets.apply α) k := by
  refine ⟨Φ.union (F.underReset Φ.current.resets), hc.left, hc.right, ?_⟩
  intro σ P α k
  exact (hc.holds σ P α k).trans
    (and_congr Iff.rfl (F.underReset_holds Φ.current.resets hg σ P α k))

end STLTableau.Section3.TransitionForm
