/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Closure.Correctness.FaithfulClosureProgress
import STLTableaux.Closure.Subsumption.InvariantTransport

/-! Auxiliary reset-support and stability lemmas for closure catalogues. -/

namespace STLTableau.Section3.FaithfulClosure
variable {Clock Var : Type*}

theorem mixed_branch_enclosingClocks [DecidableEq Clock]
    {p : Predicate Clock Var} {Λ : ClockResetSet Clock} {B : TransitionForm Clock Var}
    (hb : ConcreteMixed.catalogue.Branch p Λ B) : Λ.clocks ⊆ B.current.resets.clocks := by
  rcases hb with h | h | h
  all_goals
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h
    exact fun _ hc => (ClockResetSet.clocks_union _ _).symm ▸ Or.inr hc

theorem mixed_branch_free_enclosing_disjoint [DecidableEq Clock]
    {p : Predicate Clock Var} {Λ : ClockResetSet Clock} {B : TransitionForm Clock Var}
    (hb : ConcreteMixed.catalogue.Branch p Λ B) : Disjoint Λ.clocks B.freeClocks := by
  have hg := mixed_branch_currentGuards_empty hb
  have hr := mixed_branch_enclosingClocks hb
  apply Set.disjoint_left.2
  intro c hc hf
  rcases hf with hf | hf
  · obtain ⟨g, hgm, heq⟩ := hf
    rw [hg] at hgm
    exact hgm
  · exact hf.2 (hr hc)

end STLTableau.Section3.FaithfulClosure

namespace STLTableau.Section3
variable {Clock Var : Type*}

theorem StateForm.underlyingStable_of_included
    {S T : StateForm Clock Var} (h : ComponentsIncluded S T)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (hst : T.UnderlyingStable σ P) : S.UnderlyingStable σ P := by
  rintro φ ⟨p, hp, rfl⟩
  exact hst _ ⟨p, h.locals hp, rfl⟩

end STLTableau.Section3
