/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.ModelChecking.Preprocessing.FalsityElimination
import STLTableaux.ModelChecking.Preprocessing.NormalizedInputPreservation

/-! Exclusion of falsity in the current part of normalized judgements. -/

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

theorem normalizedReady_plain_not_false {φ : Formula Var}
    (h : predicateNormalizedReady (Predicate.plain φ : Predicate Clock Var)) :
    φ ≠ Formula.falsity := by
  intro he
  subst φ
  exact Formula.not_normalizedReady_falsity h

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

theorem normalizedReady_current_not_false {F : Section3.TransitionForm Clock Var}
    (hf : F.NormalizedReady) : Local.predicate (.plain Formula.falsity) ∉ F.current.locals := by
  intro hl
  exact Formula.not_normalizedReady_falsity (hf.1 _ hl)

end STLTableau.Section4.Finiteness

namespace STLTableau.Formula
variable {Var : Type*}

theorem robustness_eliminateFalsity_upper (φ : Formula Var) (h : φ.MixedReady)
    (σ : FiniteSignal Var) (t : σ.Time) :
    σ.Robustness (eliminateFalsity φ h).val t ≤ max (σ.Robustness φ t) (-1 : EReal) :=
  (eliminateFalsity_spec φ h).robustness_upper σ t

end STLTableau.Formula

namespace STLTableau.Formula
variable {Var : Type*}

namespace FalsityElimination
variable {φ ψ : Formula Var}

theorem atoms_ge (h : FalsityElimination φ ψ)
    (source : ∀ a, IsSubformula (.atom a) φ → a.relation = .ge)
    (a : AtomicProposition Var) (sub : IsSubformula (.atom a) ψ) : a.relation = .ge := by
  rcases h.atom_origin a sub with original | rfl
  · exact source a original
  · rfl

end FalsityElimination

theorem eliminateFalsity_atoms_ge (φ : Formula Var) (h : φ.MixedReady)
    (source : ∀ a, IsSubformula (.atom a) φ → a.relation = .ge)
    (a : AtomicProposition Var) (sub : IsSubformula (.atom a) (eliminateFalsity φ h).val) :
    a.relation = .ge := (eliminateFalsity_spec φ h).atoms_ge source a sub

/-- Being ready for the broader internal calculus does not certify normalized input. -/
theorem mixedReady_not_sufficient_for_normalizedReady :
    ¬ (∀ φ : Formula Var, φ.MixedReady → φ.NormalizedReady) :=
  fun h => not_normalizedReady_falsity (h _ .falsity)

end STLTableau.Formula

namespace STLTableau.Formula.FalsityElimination
variable {Var : Type*} {φ ψ : Formula Var}

/-- Falsity elimination fixes formulas in the normalized input grammar. -/
theorem eq_of_normalizedReady (h : FalsityElimination φ ψ) (source : φ.NormalizedReady) :
    ψ = φ := by
  induction h with
  | truth => rfl
  | falsity => exact (not_normalizedReady_falsity source).elim
  | atom => rfl
  | and _ _ left right =>
    obtain ⟨hp, hq⟩ := normalizedReady_and.mp source
    rw [left hp, right hq]
  | or _ _ left right =>
    obtain ⟨hp, hq⟩ := normalizedReady_or.mp source
    rw [left hp, right hq]
  | «until» _ _ left right =>
    obtain ⟨hp, hq⟩ := normalizedReady_until.mp source
    rw [left hp, right hq]
  | release _ _ left right =>
    obtain ⟨hp, hq⟩ := normalizedReady_release.mp source
    rw [left hp, right hq]
  | eventually I _ child => rw [child (normalizedReady_eventually.mp source)]
  | always I _ child => rw [child (normalizedReady_always.mp source)]

end STLTableau.Formula.FalsityElimination

namespace STLTableau.Formula
variable {Var : Type*}

theorem eliminateFalsity_eq_of_normalizedReady (φ : Formula Var) (mixed : φ.MixedReady)
    (ready : φ.NormalizedReady) : (eliminateFalsity φ mixed).val = φ :=
  (eliminateFalsity_spec φ mixed).eq_of_normalizedReady ready

end STLTableau.Formula
