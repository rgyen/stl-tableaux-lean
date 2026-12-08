/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.Inventory.RootFiniteAlwaysSignatures
import STLTableauxArchive.Finiteness.Inventory.RootFiniteEventualSignatures
import STLTableaux.Finiteness.Inventory.RootTemporalSignatures
import STLTableauxArchive.Finiteness.Inventory.RootUnboundedEventualSignatures
import STLTableauxArchive.Finiteness.Inventory.TemporalFamilyInventory

/-! Operand stability and finiteness lemmas for temporal signature inventories. -/

namespace STLTableau.Section4.Finiteness
open scoped STL
variable {Var : Type*}

theorem mem_rootFiniteAlwaysSignatures_operand_subformula
    (root : Formula Var) (I : BoundedTimeInterval) (φ : Formula Var)
    (hm : (I,φ) ∈ rootFiniteAlwaysSignatures root) : φ ≼ root :=
  (Formula.IsSubformula.neg (.until_right (.neg (.refl φ)))).trans
    (mem_rootFiniteAlwaysSignatures_formula_subformula root I φ hm)

theorem rootFiniteAlwaysSignatures_operand_stable
    (root : Formula Var) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (hst : σ.StablePartition root P) :
    ∀ s ∈ rootFiniteAlwaysSignatures root, ∀ j, σ.Stable (P.interval j) s.2 := by
  rintro ⟨I,φ⟩ hm j
  exact hst j φ (mem_rootFiniteAlwaysSignatures_operand_subformula root I φ hm)

theorem rootFiniteAlwaysSignatures_operand_stablePartition
    (root : Formula Var) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (hst : σ.StablePartition root P) (I : BoundedTimeInterval) (φ : Formula Var)
    (hm : (I,φ) ∈ rootFiniteAlwaysSignatures root) : σ.StablePartition φ P := by
  intro j ψ hψ
  exact hst j ψ (hψ.trans (mem_rootFiniteAlwaysSignatures_operand_subformula root I φ hm))

theorem mem_rootFiniteEventualSignatures_operand_subformula
    (root : Formula Var) (I : BoundedTimeInterval) (φ : Formula Var)
    (hm : (I,φ) ∈ rootFiniteEventualSignatures root) : φ ≼ root :=
  (Formula.IsSubformula.until_right (.refl φ)).trans
    (mem_rootFiniteEventualSignatures_formula_subformula root I φ hm)

/-- The root's fully stable partition supplies every inventory operand's stability. -/
theorem rootFiniteEventualSignatures_operand_stable
    (root : Formula Var) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (hst : σ.StablePartition root P) :
    ∀ s ∈ rootFiniteEventualSignatures root, ∀ j, σ.Stable (P.interval j) s.2 := by
  rintro ⟨I,φ⟩ hm j
  exact hst j φ (mem_rootFiniteEventualSignatures_operand_subformula root I φ hm)

/-- Full subformula stability is inherited as well as operand truth stability. -/
theorem rootFiniteEventualSignatures_operand_stablePartition
    (root : Formula Var) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (hst : σ.StablePartition root P) (I : BoundedTimeInterval) (φ : Formula Var)
    (hm : (I,φ) ∈ rootFiniteEventualSignatures root) : σ.StablePartition φ P := by
  intro j ψ hψ
  exact hst j ψ (hψ.trans
    (mem_rootFiniteEventualSignatures_operand_subformula root I φ hm))

theorem mem_rootTemporalSignatures_operand_subformula
    (root : Formula Var) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (hm : (kind,I,φ) ∈ rootTemporalSignatures root) : φ ≼ root := by
  have ht := (mem_rootTemporalSignatures_iff root kind I φ).mp hm
  apply Formula.IsSubformula.trans (φ := temporalSignatureFormula kind I φ) _ ht
  cases kind with
  | eventually => exact .until_right (.refl φ)
  | always => exact .neg (.until_right (.neg (.refl φ)))

theorem rootTemporalSignatures_operand_stablePartition
    (root : Formula Var) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (hst : σ.StablePartition root P) (kind : TemporalKind) (I : TimeInterval)
    (φ : Formula Var) (hm : (kind,I,φ) ∈ rootTemporalSignatures root) :
    σ.StablePartition φ P := by
  intro j ψ hψ
  exact hst j ψ (hψ.trans (mem_rootTemporalSignatures_operand_subformula root kind I φ hm))

theorem mem_rootUnboundedEventualSignatures_formula_iff
    (root : Formula Var) (a : NNReal) (φ : Formula Var) :
    (a,φ) ∈ rootUnboundedEventualSignatures root ↔
      Formula.eventually (.unbounded a) φ ≼ root := by
  rw [mem_rootUnboundedEventualSignatures_iff,mem_rootTemporalSignatures_iff]
  rfl

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

theorem boundedEventualParents_finite (S : Section3.StateForm Clock Var)
    (I : BoundedTimeInterval) (φ : Formula Var) : (boundedEventualParents S I φ).Finite := by
  have hinj : Function.Injective (Local.predicate : Predicate Clock Var → Local Clock Var) :=
    fun _ _ h => Local.predicate.inj h
  exact (S.locals_finite.preimage hinj.injOn).subset (fun _ h => h.1)

theorem boundedAlwaysParents_finite (S : Section3.StateForm Clock Var)
    (I : TimeInterval) (φ : Formula Var) : (boundedAlwaysParents S I φ).Finite := by
  have hinj : Function.Injective (Local.predicate (Clock := Clock) (Var := Var)) :=
    fun _ _ h => Local.predicate.inj h
  exact (S.locals_finite.preimage hinj.injOn).subset (fun _ h => h.1)

end STLTableau.Section4.Finiteness
