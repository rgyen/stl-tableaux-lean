/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Semantics.Residual.IntervalPredicate

namespace STLTableau.IntervalPredicate

variable {Clock Var : Type*}

/-- Atomic interval predicates are unclocked predicates for atomic propositions or Boolean
constants.
Here `Formula.falsity` is represented by `.neg .truth`. -/
def IsAtomic : IntervalPredicate Clock Var → Prop
  | .plain (.atom _) | .plain .truth | .plain (.neg .truth) => True
  | _ => False

@[simp] theorem atomic_plain_atom (a : AtomicProposition Var) :
    IsAtomic (IntervalPredicate.plain (.atom a) : IntervalPredicate Clock Var) := trivial

@[simp] theorem atomic_plain_truth :
    IsAtomic (IntervalPredicate.plain .truth : IntervalPredicate Clock Var) := trivial

@[simp] theorem atomic_plain_falsity :
    IsAtomic (IntervalPredicate.plain Formula.falsity : IntervalPredicate Clock Var) := trivial

end STLTableau.IntervalPredicate
