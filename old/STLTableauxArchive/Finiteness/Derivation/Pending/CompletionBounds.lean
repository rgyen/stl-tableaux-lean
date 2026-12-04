/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Finiteness.Derivation.Pending.PendingCollection
import STLTableaux.Finiteness.Derivation.Pending.PendingCompletionBase
import STLTableaux.Finiteness.Derivation.Pending.PendingComplexityBarrier

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

/-- Every actual immediate producer of a current unclocked temporal predicate is
strictly above that demand, and hence above its companion predicate in the `↑` form. -/
theorem RawBranch.plain_timed_producer_above [DecidableEq Clock]
    {p : Predicate Clock Var} {B : MixedJ Clock Var} (hB : RawBranch p B)
    (c : Clock) (m : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (hq : Predicate.plain (timedFormula kind I φ) ∈ B.currentPredicates) :
    (Predicate.plain (timedFormula kind I φ) : Predicate Clock Var).complexity < p.complexity ∧
      (Predicate.upper c m kind I φ).complexity < p.complexity := by
  have h := hB.current_smaller _ hq
  exact ⟨h, (plain_timed_above_upper c m kind I φ).trans h⟩

/-- Once selection is at or below an upper demand's rank, an actual raw branch
cannot regenerate the corresponding unclocked predicate among its current children. -/
theorem RawBranch.no_plain_timed_of_le_upper [DecidableEq Clock]
    {p : Predicate Clock Var} {B : MixedJ Clock Var} (hB : RawBranch p B)
    (c : Clock) (m : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (hp : p.complexity ≤ (Predicate.upper c m kind I φ).complexity) :
    Predicate.plain (timedFormula kind I φ) ∉ B.currentPredicates := by
  intro hq
  exact (Nat.not_lt_of_ge hp) (hB.plain_timed_producer_above c m kind I φ hq).2

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness.PendingCompletionBase
open Section3
variable {Clock Var : Type*} [DecidableEq Clock]

theorem nonempty_resolve_zero (J : MixedJ Clock Var) (hz : pendingWeight J = 0) :
    Nonempty (Resolve J J J) := ⟨resolve_zero J hz⟩

end STLTableau.Section4.Finiteness.PendingCompletionBase

namespace STLTableau.Section4.Finiteness.PendingCollection
open Section3
variable {Clock Var : Type*}

@[simp] theorem collect_eq_nil {α : Type*} (L : List α) : collect L = [] ↔ L = [] := by
  classical
  exact List.dedup_eq_nil _

end STLTableau.Section4.Finiteness.PendingCollection
