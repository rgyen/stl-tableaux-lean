/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableauxArchive.Examples.UpperAlwaysClosure
import STLTableauxArchive.Closure.Expansion.RuleSourceComplexity

open STLTableau.Section3

#check ConcreteContextual.catalogue
#check TransitionForm.AlphaEquivalent.current_property
#check UpperAlwaysClosure.ruleClosed_forced

run_elab do
  for name in #[``ConcreteContextual.catalogue, ``TransitionForm.AlphaEquivalent.current_property,
      ``UpperAlwaysClosure.ruleClosed_forced] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
