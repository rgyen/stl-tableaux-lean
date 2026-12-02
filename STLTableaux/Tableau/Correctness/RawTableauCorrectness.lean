/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Tableau.Traces.RawTableauTraceLemmas
import STLTableaux.Tableau.Construction.RawGeneratorPath
namespace STLTableau.Section4.RawGenerated
open Section3 Generated
variable {Clock Var : Type*}
theorem recognizes_iff_formula [DecidableEq Clock] [Infinite Clock]
    (X : Set Var) (Xc : Set Clock) (φ : Formula Var) (hφ : φ.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (hst : σ.StablePartition φ P) :
    (closureTableau ConcreteMixed.catalogue X Xc
      (Section3.StateForm.ofLocal (.predicate (.plain φ)))).recognizes labels_finite σ P ↔
      σ.Satisfies φ ⟨0, le_rfl, σ.horizon_pos⟩ :=
  ⟨formula_of_recognizes X Xc φ hφ σ P,
    recognizes_of_formula X Xc φ hφ σ P hst⟩
end STLTableau.Section4.RawGenerated
