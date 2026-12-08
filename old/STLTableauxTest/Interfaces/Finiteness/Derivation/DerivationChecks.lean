/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.Derivation.JudgementResolutionConsequences
import STLTableauxArchive.Finiteness.Derivation.ResolutionNumericSupport

open STLTableau.Section4.Finiteness

#check RawBranch.sound
#print axioms RawBranch.sound
#check FrozenByUpper.defer
#print axioms FrozenByUpper.defer

#check Resolve.atomic_plainAnd
#print axioms Resolve.atomic_plainAnd

#check FrozenByUpper.check
#print axioms FrozenByUpper.check

#check ACIdem.gather_reset_right
#check ACIdem.split_consistent_resets
#print axioms ACIdem.gather_reset_right
#print axioms ACIdem.split_consistent_resets

#check Resolve.nonPredicate_recover
#print axioms Resolve.nonPredicate_recover

#check Resolve.Evaluated
#check Resolve.recover
#print axioms Resolve.recover
