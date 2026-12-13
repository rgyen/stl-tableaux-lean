/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxTest.Regression.NonStrictPositiveChecks
import STLTableauxArchive.ModelChecking.Preprocessing.ClosedStrengthening

namespace NonStrictPositiveChecks
open STLTableau

def negativeAtom : AtomicProposition Unit := ⟨1, fun _ => (), fun _ => -2, .ge⟩

def numeric : Formula Unit := .neg (.atom negativeAtom)

theorem numeric_closed_strengthening (t : σ.Time) :
    σ.Satisfies (numeric.closeNonStrictAtoms.thresholdShift 1) t := by
  norm_num [numeric, Formula.closeNonStrictAtoms, Formula.thresholdShift,
    AtomicProposition.closeNonStrict, FiniteSignal.Satisfies,
    AtomicProposition.Holds, negativeAtom, RealRelation.Holds]

theorem numeric_strengthening_implies_original (t : σ.Time) :
    σ.Satisfies numeric t :=
  σ.satisfies_of_closed_strengthening numeric 1 (by norm_num) t
    (numeric_closed_strengthening t)

theorem numeric_margin (t : σ.Time) : (1 : EReal) < σ.Robustness numeric t := by
  change (1 : EReal) < -((-2 : ℝ) : EReal)
  norm_cast

theorem numeric_margin_implies_closed_strengthening (t : σ.Time) :
    σ.Satisfies (numeric.closeNonStrictAtoms.thresholdShift 1) t :=
  σ.satisfies_closed_strengthening_of_robustness_gt numeric 1 t (numeric_margin t)

run_elab do
  for name in #[``numeric_closed_strengthening,
      ``numeric_strengthening_implies_original,
      ``numeric_margin,
      ``numeric_margin_implies_closed_strengthening] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"

end NonStrictPositiveChecks

run_elab do
  for name in #[``STLTableau.Formula.NormalizedReady.thresholdShift,
      ``STLTableau.FiniteSignal.satisfies_of_closed_strengthening,
      ``STLTableau.FiniteSignal.satisfies_closed_strengthening_of_robustness_gt] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"
