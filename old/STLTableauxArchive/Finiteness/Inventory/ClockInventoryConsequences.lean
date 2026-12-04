/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Finiteness.Inventory.ClockSupport
import STLTableaux.Finiteness.Inventory.RootClockConstants
import STLTableaux.Finiteness.Inventory.RootTemporalSignatures
import STLTableauxArchive.Finiteness.Inventory.NormalizedFormConstants

/-! Monotonicity and support estimates for the earlier clock inventories. -/

namespace STLTableau.Section4.Finiteness
open scoped STL
variable {Var : Type*}

theorem upper_signature_mem_of_formula_subformula {Clock : Type*}
    (root : Formula Var) (c : Clock) (b : Marker) (kind : TemporalKind)
    (I : TimeInterval) (φ : Formula Var)
    (h : (Section3.Predicate.upper c b kind I φ).formula ≼ root) :
    (kind,I,φ) ∈ rootTemporalSignatures root := by
  apply (mem_rootTemporalSignatures_iff root kind I φ).mpr
  cases kind <;> exact h

theorem bounded_signature_mem_of_formula_subformula {Clock : Type*}
    (root : Formula Var) (c d : Clock) (b q : Marker) (kind : TemporalKind)
    (I : TimeInterval) (φ : Formula Var)
    (h : (Section3.Predicate.bounded c d b q kind I φ).formula ≼ root) :
    (kind,I,φ) ∈ rootTemporalSignatures root := by
  apply (mem_rootTemporalSignatures_iff root kind I φ).mpr
  cases kind <;> exact h

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
open STLTableau.ExpansionRule
open scoped STL
variable {Clock Var : Type*}

/-- Literal syntactic subformula confinement entails numeric confinement. -/
theorem rootClockConstants_mono {φ root : Formula Var} (h : φ ≼ root) :
    rootClockConstants φ ⊆ rootClockConstants root := by
  classical
  induction h with
  | refl => exact Finset.Subset.refl _
  | neg h ih => exact ih
  | and_left h ih => exact fun a ha => Finset.mem_union_left _ (ih ha)
  | and_right h ih => exact fun a ha => Finset.mem_union_right _ (ih ha)
  | until_left h ih => exact fun a ha => Finset.mem_union_left _ (Finset.mem_union_right _ (ih ha))
  | until_right h ih => exact fun a ha => Finset.mem_union_right _ (ih ha)

theorem numeric_mono {C D : Finset NNReal} (hCD : C ⊆ D)
    {F : Section3.TransitionForm Clock Var} (h : FormConstantsWithin C F) :
    FormConstantsWithin D F :=
  ⟨⟨fun g hg => hCD (h.1.1 g hg),fun c a ha => hCD (h.1.2 c a ha)⟩,
    fun N hN => ⟨fun g hg => hCD ((h.2 N hN).1 g hg),
      fun c a ha => hCD ((h.2 N hN).2 c a ha)⟩⟩

/-- Every actual raw mixed branch is confined to its source formula's constants. -/
theorem mixed_branch_numeric_constants [DecidableEq Clock]
    {p : Predicate Clock Var} {R : Section3.TransitionForm Clock Var}
    (h : ConcreteMixed.catalogue.Branch p ClockResetSet.empty R) :
    FormConstantsWithin (rootClockConstants p.formula) R := by
  rcases h with h | h | h
  · obtain ⟨p,E,Ψ,F,rfl,hr,hm,hn,rfl⟩ := h
    exact underReset_numeric_constants _ F _ (finite_raw_branch_numeric_constants hr hm hn)
      (reset_empty _)
  · obtain ⟨p,E,Ψ,F,rfl,hr,hm,hn,rfl⟩ := h
    exact underReset_numeric_constants _ F _ (infinite_raw_branch_numeric_constants hr hm hn)
      (reset_empty _)
  · obtain ⟨c,m,kind,a,φ,F,rfl,hn,rfl⟩ := h
    apply underReset_numeric_constants _ F _ _ (reset_empty _)
    have hh := opening_raw_branch_numeric_constants c m kind a φ hn
    cases kind <;> exact hh

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness.FiniteInventory
open Section3
variable {Clock Var Slot : Type*} [Fintype Slot]

 theorem transition_allClocks_card_le (P : Finset (Formula Var))
    (t : Slot → Triple Clock Var) {S : Section3.TransitionForm Clock Var}
    (hS : TransitionWithin (locals P t) (guards t) (resets t) S) :
    S.allClocks_finite.toFinset.card ≤ 3 * Fintype.card Slot := by
  classical
  exact (Finset.card_le_card (by
    intro c hc
    exact transition_allClocks_subset P t hS (by simpa using hc))).trans (clocks_card_le t)

end STLTableau.Section4.Finiteness.FiniteInventory
