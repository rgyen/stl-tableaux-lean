import STLTableaux.Closure.Catalogue.FaithfulAlphaCatalogue
import STLTableaux.Closure.Catalogue.FaithfulContextualFreshBranch
import STLTableaux.Closure.Correctness.FaithfulClosureProgress
import STLTableaux.Closure.Subsumption.FaithfulClosureOrder

/-! Actual raw branch alpha representatives, under a fixed enclosing reset.
The inherited reset is outside the alpha conversion of the raw rule branch. -/
namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace ConcreteContextual

/-- The raw represented branch is alpha-converted before applying Λ. -/
def Branch [DecidableEq Clock] (p : Predicate Clock Var) (Λ : ClockResetSet Clock)
    (B : TransitionForm Clock Var) : Prop :=
  ∃ R A, ConcreteMixed.catalogue.Branch p ClockResetSet.empty R ∧
    TransitionForm.AlphaEquivalent A R ∧ B = A.underReset Λ

noncomputable def catalogue [DecidableEq Clock] : ClosureCatalogue Clock Var where
  Admitted := ConcreteMixed.catalogue.Admitted
  Branch := Branch
  branch_exists := by
    intro p hp hn Λ
    obtain ⟨R, hR⟩ := ConcreteMixed.catalogue.branch_exists p hp hn ClockResetSet.empty
    exact ⟨R.underReset Λ, R, R, hR, .refl R, rfl⟩
  branch_reduced := by
    rintro p Λ B ⟨R, A, hR, ha, rfl⟩ q hq
    exact ((ha.current_property (fun q => q.complexity < p.complexity)
      (fun e q => by rw [Predicate.complexity_rename])).2
      (ConcreteMixed.catalogue.branch_reduced hR)) q hq
  branch_sound := by
    rintro p Λ B ⟨R, A, hR, ha, rfl⟩ σ P α k hk hi hs
    have hg : A.current.guards = ∅ :=
      ha.current_guards.trans (FaithfulClosure.mixed_branch_currentGuards_empty hR)
    have hsA := (TransitionForm.underReset_holds A Λ hg σ P α k).1 hs
    have hsR := (ha.holds σ P (Λ.apply α) k).1 hsA
    have hp := ConcreteMixed.catalogue.branch_sound hR σ P (Λ.apply α) k hk
      (by simpa only [ClockResetSet.apply_empty] using hi) hsR
    simpa only [ClockResetSet.apply_empty] using hp

theorem branch_rebase [DecidableEq Clock]
    {p : Predicate Clock Var} {Λ : ClockResetSet Clock} {B Ψ : TransitionForm Clock Var}
    (hb : catalogue.Branch p Λ B) (hs : SyntacticallySubsumed B Ψ) :
    ∃ C, catalogue.Branch p Ψ.current.resets C ∧ SyntacticallySubsumed C Ψ := by
  obtain ⟨R, A, hR, ha, rfl⟩ := hb
  exact ⟨A.underReset Ψ.current.resets, ⟨R, A, hR, ha, rfl⟩,
    FaithfulClosure.underReset_target_subsumed A Ψ Λ hs⟩

theorem branch_change_reset [DecidableEq Clock]
    {p : Predicate Clock Var} {Λ : ClockResetSet Clock} {B : TransitionForm Clock Var}
    (hb : catalogue.Branch p Λ B) (Μ : ClockResetSet Clock) :
    ∃ C, catalogue.Branch p Μ C := by
  obtain ⟨R, A, hR, ha, rfl⟩ := hb
  exact ⟨A.underReset Μ, R, A, hR, ha, rfl⟩

end ConcreteContextual
end STLTableau.Section3
