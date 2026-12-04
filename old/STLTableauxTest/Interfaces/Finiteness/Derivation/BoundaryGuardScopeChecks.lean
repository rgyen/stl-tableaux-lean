/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.Derivation.BoundaryRuleConsequences
import STLTableauxArchive.Finiteness.Derivation.BoundaryBranchConditions

open STLTableau.Section4.Finiteness.BoundaryGuardScope

#check absent_restrict
#check absent_union_singleton
#check safe_defer_guard_under_reset
#check safe_check_guard_under_reset
#print axioms safe_defer_guard_under_reset
#print axioms safe_check_guard_under_reset

#check defer_guard_absent
#check check_guard_eq
#check safe_boundary_guard_under_reset
#print axioms defer_guard_absent
#print axioms safe_boundary_guard_under_reset
