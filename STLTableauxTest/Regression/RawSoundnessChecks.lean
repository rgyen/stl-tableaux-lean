/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Tableau.Correctness.RawTableauCorrectness
import STLTableaux.Finiteness.Correctness.RawFiniteTableau
import STLTableaux.Finiteness.Inventory.RootTableauInventory

namespace STLTableau.Section3
variable {Clock Var : Type*} [DecidableEq Clock]
/-- C.16 uses only numeric input invariants and non-predicate output truth.
No satisfied predicate, separation, or past-invariant hypothesis is added. -/
example {anchor F : TransitionForm Clock Var}
    (hc : ConcreteMixed.catalogue.IsClosure anchor F)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hi : anchor.EvaluatedNumeric σ P α k) (hs : F.nonPredicateHolds σ P α k) :
    F.EvaluatedNumeric σ P α k :=
  ConcreteMixed.minimal_closure_numeric hc σ P α k hi hs
end STLTableau.Section3

namespace STLTableau.Section4
open Section3
/-- Raw recognition soundness does not require a stable partition. -/
example (φ : Formula Unit) (ready : φ.MixedReady)
    (σ : FiniteSignal Unit) (P : IntervalPartition σ.domain)
    (h : (Generated.closureTableau (ConcreteMixed.catalogue (Clock := Nat))
      Set.univ Set.univ (Section3.StateForm.ofLocal (.predicate (.plain φ)))).recognizes
        Generated.labels_finite σ P) :
    σ.Satisfies φ ⟨0, le_rfl, σ.horizon_pos⟩ :=
  RawGenerated.formula_of_recognizes Set.univ Set.univ φ ready σ P h

/-- The same input grammar, signal and stable partition give the raw iff. -/
example (φ : Formula Unit) (ready : φ.MixedReady)
    (σ : FiniteSignal Unit) (P : IntervalPartition σ.domain)
    (stable : σ.StablePartition φ P) :
    (Generated.closureTableau (ConcreteMixed.catalogue (Clock := Nat))
      Set.univ Set.univ (Section3.StateForm.ofLocal (.predicate (.plain φ)))).recognizes
        Generated.labels_finite σ P ↔ σ.Satisfies φ ⟨0, le_rfl, σ.horizon_pos⟩ :=
  RawGenerated.recognizes_iff_formula Set.univ Set.univ φ ready σ P stable

/-- The allocation palette and numerical bounds are unchanged by raw admission. -/
example (φ : Formula Unit) :
    RawFiniteness.finiteRootClocks (Clock := Nat) φ =
      Finiteness.finiteRootClocks (Clock := Nat) φ := rfl

/-- The finite result is an actual support restriction at every visited state,
including next guards/resets and stored inputs, on one run for all valuations. -/
example (φ : Formula Unit) (ready : φ.MixedReady)
    (σ : FiniteSignal Unit) (P : IntervalPartition σ.domain)
    (stable : σ.StablePartition φ P) (truth : σ.Satisfies φ ⟨0, le_rfl, σ.horizon_pos⟩) :
    ∃ p : Path Nat (ClosureState Nat Unit),
      p.run (RawFiniteness.finiteTableau Set.univ φ) ∧
      p.accepting (RawFiniteness.finiteTableau Set.univ φ) ∧
      Finiteness.Subgraph.AllStates {s | s.form.allClocks ⊆
        ((RawFiniteness.finiteRootClocks (Clock := Nat) φ : Finset Nat) : Set Nat) ∧
        (Section3.TransitionForm.ofState s.generator).allClocks ⊆
          ((RawFiniteness.finiteRootClocks (Clock := Nat) φ : Finset Nat) : Set Nat)} p ∧
      ∀ α, (p.trace Generated.labels Generated.labels_finite).holds σ P α ⟨0, by omega⟩ :=
  RawFiniteness.finiteTableau_complete_with_allocation Set.univ φ ready σ P stable truth

example (φ : Formula Unit) :
    (RawFiniteness.finiteTableau (Clock := Nat) Set.univ φ).states.Finite :=
  RawFiniteness.finiteTableau_states_finite Set.univ φ
end STLTableau.Section4
