import STLTableauxArchive.Closure.Catalogue.FaithfulAlphaCatalogue

namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace ClosureCatalogue
/-- Literal alpha closure of the concrete normalized branches. Its soundness
and strict complexity decrease follow from real permutation transport. -/
def alphaSaturated (E : ClosureCatalogue Clock Var) : ClosureCatalogue Clock Var where
  Admitted := E.Admitted
  Branch p Λ B := ∃ B₀, E.Branch p Λ B₀ ∧ TransitionForm.AlphaEquivalent B B₀
  branch_exists p hp hn Λ := by
    obtain ⟨B,hB⟩ := E.branch_exists p hp hn Λ
    exact ⟨B,B,hB,.refl B⟩
  branch_reduced := by
    rintro p Λ B ⟨B₀,hB,hα⟩ q hq
    exact ((hα.current_property (fun q => q.complexity < p.complexity)
      (fun e q => by rw [Predicate.complexity_rename])).2 (E.branch_reduced hB)) q hq
  branch_sound := by
    rintro p Λ B ⟨B₀,hB,hα⟩ σ P α k hk hi hs
    exact E.branch_sound hB σ P α k hk hi ((hα.holds σ P α k).1 hs)

theorem alphaSaturated_branch_iff (E : ClosureCatalogue Clock Var)
    (p : Predicate Clock Var) (Λ : ClockResetSet Clock) (B : TransitionForm Clock Var) :
    E.alphaSaturated.Branch p Λ B ↔
      ∃ B₀, E.Branch p Λ B₀ ∧ TransitionForm.AlphaEquivalent B B₀ := Iff.rfl

theorem alphaSaturated_branch_alpha (E : ClosureCatalogue Clock Var)
    {p : Predicate Clock Var} {Λ : ClockResetSet Clock} {B C : TransitionForm Clock Var}
    (h : E.alphaSaturated.Branch p Λ B) (ha : TransitionForm.AlphaEquivalent C B) :
    E.alphaSaturated.Branch p Λ C := by
  obtain ⟨B₀,hB,hα⟩ := h
  exact ⟨B₀,hB,ha.trans hα⟩
end ClosureCatalogue
end STLTableau.Section3
