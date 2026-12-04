/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Closure.Catalogue.FaithfulContextualCatalogue
import STLTableaux.Finiteness.Inventory.RootClockConstants
import STLTableauxArchive.Finiteness.Inventory.ClockInventoryConsequences
import STLTableauxArchive.Finiteness.Inventory.NormalizedFormConstants

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

theorem reset_rename_iff (C : Finset NNReal) (Λ : ClockResetSet Clock)
    (e : Equiv.Perm Clock) : ResetConstantsWithin C (Λ.rename e) ↔ ResetConstantsWithin C Λ := by
  constructor
  · intro h c a ha
    apply h (e c) a
    simpa only [ClockResetSet.rename,Equiv.symm_apply_apply] using ha
  · intro h c a ha
    exact h (e.symm c) a ha

theorem state_rename_iff (C : Finset NNReal) (S : Section3.StateForm Clock Var)
    (e : Equiv.Perm Clock) : StateConstantsWithin C (S.rename e) ↔ StateConstantsWithin C S := by
  constructor
  · intro h
    refine ⟨fun g hg => h.1 (Guard.rename e g) ⟨g,hg,rfl⟩,
      (reset_rename_iff C S.resets e).mp h.2⟩
  · intro h
    refine ⟨?_,(reset_rename_iff C S.resets e).mpr h.2⟩
    rintro g ⟨g,hg,rfl⟩
    exact h.1 g hg


/-- Every root inventory contains zero. -/
theorem zero_mem_rootClockConstants (root : Formula Var) : 0 ∈ rootClockConstants root := by
  classical
  induction root with
  | truth | atom => simp [rootClockConstants]
  | neg φ ih => exact ih
  | and φ ψ ihφ ihψ => exact Finset.mem_union_left _ ihφ
  | «until» I φ ψ ihφ ihψ => exact Finset.mem_union_right _ ihψ

private theorem state_alphaReset_iff (C : Finset NNReal) (S : Section3.StateForm Clock Var)
    (e : Equiv.Perm Clock) : StateConstantsWithin C (S.alphaReset e) ↔ StateConstantsWithin C S := by
  exact and_congr Iff.rfl (reset_rename_iff C S.resets e)

/-- Scoped alpha conversion changes names, never numeric thresholds or resets. -/
theorem alpha_numeric_constants_iff (C : Finset NNReal)
    {F G : Section3.TransitionForm Clock Var} (h : Section3.TransitionForm.AlphaEquivalent F G) :
    FormConstantsWithin C F ↔ FormConstantsWithin C G := by
  induction h with
  | refl => rfl
  | outer F e hf =>
    apply and_congr (state_alphaReset_iff C F.current e)
    cases hn : F.nextPart with
    | none => simp [Section3.TransitionForm.alphaOuter,hn]
    | some N =>
      simpa only [Section3.TransitionForm.alphaOuter,hn,Option.map_some,
        Option.some.injEq,forall_eq'] using state_rename_iff C N e
  | next F e hf =>
    apply and_congr Iff.rfl
    cases hn : F.nextPart with
    | none => simp [Section3.TransitionForm.alphaNext,hn]
    | some N =>
      simpa only [Section3.TransitionForm.alphaNext,hn,Option.map_some,
        Option.some.injEq,forall_eq'] using state_alphaReset_iff C N e
  | symm h ih => exact ih.symm
  | trans h g ih ig => exact ih.trans ig

/-- Actual scoped branches introduce only root constants; inherited assignments
are required to be confined explicitly and may otherwise contain arbitrary values. -/
theorem contextual_branch_numeric_constants [DecidableEq Clock]
    (root : Formula Var) {p : Predicate Clock Var} {Γ : ClockResetSet Clock}
    {B : Section3.TransitionForm Clock Var}
    (hb : ConcreteContextual.catalogue.Branch p Γ B) (hp : p.formula ≼ root)
    (hΓ : ResetConstantsWithin (rootClockConstants root) Γ) :
    FormConstantsWithin (rootClockConstants root) B := by
  obtain ⟨R,A,hR,ha,rfl⟩ := hb
  apply underReset_numeric_constants _ A Γ _ hΓ
  apply numeric_mono (rootClockConstants_mono hp)
  exact (alpha_numeric_constants_iff _ ha).mpr (mixed_branch_numeric_constants hR)

end STLTableau.Section4.Finiteness
