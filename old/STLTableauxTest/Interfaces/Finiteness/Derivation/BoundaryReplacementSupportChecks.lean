/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.Derivation.BoundaryRuleConsequences
import STLTableauxArchive.Finiteness.Derivation.BoundaryBranchConditions
open STLTableau.Section4.Finiteness
#check boundaryReplacement_syntax_subset
#check boundaryReplacement_resetNames_subset
#check boundaryReplacement_freeClocks
#check boundaryReplacement_private
#check boundaryReplacement_source_next_disjoint
#check Resolve.boundaryReplacement
#print axioms boundaryReplacement_syntax_subset
#print axioms boundaryReplacement_resetNames_subset
#print axioms boundaryReplacement_freeClocks
#print axioms boundaryReplacement_private
#print axioms boundaryReplacement_source_next_disjoint
#print axioms Resolve.boundaryReplacement

#check boundaryReplacement_nextPrivate
#check boundaryReplacement_nextSyntaxClocks
#print axioms boundaryReplacement_nextPrivate
