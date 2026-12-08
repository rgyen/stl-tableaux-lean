import STLTableaux.ModelChecking.Preprocessing.NormalizedInput
import STLTableaux.Syntax.InputSyntax

/-! Normalization produces a formula Boolean-equivalent to the original negation. -/
namespace STLTableau.Formula
variable {Var : Type*}

theorem satisfies_normalizeViolation (φ : Formula Var) (σ : FiniteSignal Var)
    (t : σ.Time) :
    σ.Satisfies (Formula.neg φ).normalizeForTableau t ↔ ¬ σ.Satisfies φ t := by
  exact satisfies_normalizeForTableau (.neg φ) σ t

run_elab do
  for name in #[``satisfies_normalizeViolation] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"
end STLTableau.Formula
