/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Semantics.Stability.FiniteFamilyRefinement

/-! Common fully stable partitions for a finite family of formulas. -/

namespace STLTableau.FiniteSignal
open scoped STL

/-- Finitely many individually finite-variable formulas admit a common fully
stable partition that also refines a supplied base partition. -/
theorem exists_common_stable_refinement_finite {Var ι : Type*} [Finite ι]
    (σ : FiniteSignal Var) (P₀ : IntervalPartition σ.domain)
    (φ : ι → Formula Var) (hφ : ∀ i, σ.HasFiniteVariability (φ i)) :
    ∃ R : IntervalPartition σ.domain, R ⊑ P₀ ∧
      ∀ i, σ.StablePartition (φ i) R := by
  classical
  letI := Fintype.ofFinite ι
  choose P hP using hφ
  obtain ⟨R, hR₀, hRs, _⟩ := P₀.exists_common_refinement_finset (Finset.univ.image P)
  refine ⟨R, hR₀, fun i => ?_⟩
  exact (hP i).of_finer (hRs (P i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))

end STLTableau.FiniteSignal
