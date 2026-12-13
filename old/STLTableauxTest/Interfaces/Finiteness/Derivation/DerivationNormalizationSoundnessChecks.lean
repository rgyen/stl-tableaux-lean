/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.Derivation.JudgementResolutionConsequences
import STLTableauxArchive.Finiteness.Derivation.ResolutionNumericSupport

open STLTableau.Section4.Finiteness

#check SafeNormalization.paired_reset
#check SafeNormalization.nested_pair_reset
#print axioms SafeNormalization.nested_pair_reset

#check SafeNormalization.underReset_pair

#check unsafe_resolve_normalization
#print axioms unsafe_resolve_normalization
