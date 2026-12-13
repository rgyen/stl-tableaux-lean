/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.Derivation.Branches.NormalizedBranchConsequences
import STLTableauxArchive.Finiteness.Derivation.Branches.RawBranchTripleSupport

open STLTableau.Section4.Finiteness

#check exists_selected_branch_history_with_support
#print axioms exists_selected_branch_history_with_support

#check RawBranch.new_support_disjoint_history
#print axioms RawBranch.new_support_disjoint_history
