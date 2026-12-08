/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Syntax.InputSyntax
import STLTableaux.Semantics.Robustness.RobustnessShift
import STLTableaux.ModelChecking.Preprocessing.NonStrictAtoms

namespace STLTableau.Formula
variable {Var : Type*}

theorem NormalizedReady.thresholdShift {φ : Formula Var} (ready : φ.NormalizedReady) (ε : ℝ) :
    (φ.thresholdShift ε).NormalizedReady := by
  induction ready generalizing ε with
  | truth => exact .truth
  | atom a => exact .atom _
  | and _ _ ihφ ihψ => exact .and (ihφ ε) (ihψ ε)
  | or _ _ ihφ ihψ =>
    simpa only [Formula.or, Formula.thresholdShift, neg_neg] using
      (NormalizedReady.or (ihφ ε) (ihψ ε))
  | «until» _ _ ihφ ihψ => exact .until (ihφ ε) (ihψ ε)
  | release _ _ ihφ ihψ =>
    simpa only [Formula.release, Formula.thresholdShift, neg_neg] using
      (NormalizedReady.release (ihφ ε) (ihψ ε))
  | eventually I _ ih => exact .eventually I (ih ε)
  | always I _ ih =>
    simpa only [Formula.always, Formula.eventually, Formula.thresholdShift, neg_neg] using
      (NormalizedReady.always I (ih ε))

end STLTableau.Formula

namespace STLTableau
namespace FiniteSignal
variable {Var : Type*} (σ : FiniteSignal Var)

/-- A strictly positive closed-margin strengthening entails the original
Boolean formula, even for formulas outside positive normalized syntax. -/
theorem satisfies_of_closed_strengthening (φ : Formula Var) (δ : ℝ)
    (positive : 0 < δ) (t : σ.Time)
    (truth : σ.Satisfies (φ.closeNonStrictAtoms.thresholdShift δ) t) :
    σ.Satisfies φ t := by
  have lower := σ.robustness_ge_of_satisfies_strengthening φ.closeNonStrictAtoms
    φ.closeNonStrictAtoms_all_ge δ t truth
  rw [σ.robustness_closeNonStrictAtoms φ t] at lower
  exact σ.satisfies_of_robustness_pos φ t ((EReal.coe_pos.mpr positive).trans_le lower)

/-- A quantitative margin above δ gives the Boolean closed strengthening.
No finite-variability or Boolean-equivalence premise is used. -/
theorem satisfies_closed_strengthening_of_robustness_gt (φ : Formula Var) (δ : ℝ)
    (t : σ.Time) (margin : (δ : EReal) < σ.Robustness φ t) :
    σ.Satisfies (φ.closeNonStrictAtoms.thresholdShift δ) t := by
  apply σ.satisfies_strengthening_of_robustness_gt φ.closeNonStrictAtoms
    φ.closeNonStrictAtoms_all_ge δ t
  simpa only [σ.robustness_closeNonStrictAtoms φ t] using margin
end FiniteSignal

end STLTableau
