/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Correctness.RawClosureCompleteness
import STLTableaux.Tableau.Support.FreeClockRestriction

namespace STLTableau.Section3.RawClosure
open STLTableau.Section4.Finiteness
variable {Clock Var : Type*} [DecidableEq Clock]

omit [DecidableEq Clock] in
private theorem underReset_empty (F : TransitionForm Clock Var) :
    F.underReset ClockResetSet.empty = F := by
  have hR (R : ClockResetSet Clock) : R.union ClockResetSet.empty = R := by
    have ext {A B : ClockResetSet Clock} (h : A.value = B.value) : A = B := by
      cases A; cases B; cases h; rfl
    apply ext
    funext c
    change (match R.value c with | some a => some a | none => none) = R.value c
    cases R.value c <;> rfl
  cases F with
  | mk S N => cases S; simp only [TransitionForm.underReset, hR]

private theorem raw_underReset_free_subset {p : Predicate Clock Var} {J : MixedJ Clock Var}
    (raw : RawBranch p J) {G : TransitionForm Clock Var}
    (hn : TransitionForm.normalize? J = some G) (R : ClockResetSet Clock) :
    (G.underReset R).freeClocks ⊆ clocks p \ R.clocks := by
  have h0 := raw_catalogue_branch raw hn ClockResetSet.empty
  rw [underReset_empty G] at h0
  have hg := FaithfulClosure.mixed_branch_currentGuards_empty h0
  intro c hc
  obtain ⟨hcG, hcR⟩ := TransitionForm.freeClocks_underReset_subset G R hg hc
  exact ⟨ConcreteMixed.branch_freeClocks h0 hcG, hcR⟩

theorem branch_free_subset {p : Predicate Clock Var} {R : ClockResetSet Clock}
    {B : TransitionForm Clock Var} (hb : ConcreteMixed.catalogue.Branch p R B) :
    B.freeClocks ⊆ clocks p \ R.clocks := by
  rcases hb with h | h | h
  · obtain ⟨p₀, E, J, G, rfl, hr, hm, hn, rfl⟩ := h
    exact raw_underReset_free_subset (.finite hr hm) hn R
  · obtain ⟨p₀, E, J, G, rfl, hr, hm, hn, rfl⟩ := h
    exact raw_underReset_free_subset (.infinite hr hm) hn R
  · obtain ⟨c, m, kind, a, φ, G, rfl, hn, rfl⟩ := h
    exact raw_underReset_free_subset (.opening c m kind a φ) hn R

/-- Every raw minimal closure has only free names already free in its source.
This uses literal restriction and minimality, not a change of representatives. -/
theorem closure_free_subset {F U : TransitionForm Clock Var}
    (hc : ConcreteMixed.catalogue.IsClosure F U) : U.freeClocks ⊆ F.freeClocks := by
  let A := F.freeClocks
  let V := U.restrictFree A
  have hFV : SyntacticallySubsumed F V :=
    hc.extension.restrictFree_target A (Set.Subset.refl _)
  have hVU : SyntacticallySubsumed V U := U.restrictFree_subsumed A
  have hclosed : ConcreteMixed.catalogue.IsClosed V := by
    intro p hp
    have hpU : Local.predicate p ∈ U.current.locals := hp.1
    rcases hc.closed p hpU with hn | ⟨B, hb, hs⟩
    · exact Or.inl hn
    · refine Or.inr ⟨B, hb, hs.restrictFree_target A ?_⟩
      intro c hcf
      obtain ⟨hpred, hn⟩ := branch_free_subset hb hcf
      exact (hp.2 hpred).resolve_right hn
  have hUV := hc.minimal V hFV hclosed hVU
  intro c hfree
  apply U.restrictFree_freeClocks_subset A
  rcases hfree with ⟨g, hg, he⟩ | ⟨hb, hn⟩
  · exact Or.inl ⟨g, hUV.current.guards hg, he⟩
  · exact Or.inr (hUV.unboundBody_mono ⟨hb, hn⟩)

theorem state_closure_free_subset {S : StateForm Clock Var} {U : TransitionForm Clock Var}
    (hc : ConcreteMixed.catalogue.IsClosure (TransitionForm.ofState S) U) :
    U.freeClocks ⊆ S.freeClocks := by
  simpa only [TransitionForm.freeClocks, TransitionForm.ofState,
    TransitionForm.bodyFreeClocks, StateForm.freeClocks, Set.union_empty]
    using closure_free_subset hc

end STLTableau.Section3.RawClosure
