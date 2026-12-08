import STLTableauxTest.Regression.ModelCheckingNegationChecks
import STLTableauxArchive.ModelChecking.Preprocessing.NormalizationFixedPoints

namespace ModelCheckingNegationChecks
open STLTableau

def compound : Formula Unit := Formula.and
  (Formula.untimedUntil
    (Formula.always (.unbounded 0) (.atom geAtom))
    (Formula.eventually (.unbounded 0) (.atom geAtom)))
  (Formula.release (.unbounded 0) (.atom geAtom) (.atom geAtom))

theorem compound_ready : compound.NormalizedReady :=
  .and (.until (.always _ (.atom geAtom)) (.eventually _ (.atom geAtom)))
    (.release (.atom geAtom) (.atom geAtom))

theorem compound_normalization_fixed : compound.normalizeForTableau = compound :=
  compound_ready.normalizeForTableau_eq

theorem compound_double_negation_exact :
    (Formula.neg (Formula.neg compound)).normalizeForTableau = compound :=
  compound_ready.normalize_double_neg_eq

run_elab do
  for name in #[``compound_ready, ``compound_normalization_fixed, ``compound_double_negation_exact] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"

end ModelCheckingNegationChecks
