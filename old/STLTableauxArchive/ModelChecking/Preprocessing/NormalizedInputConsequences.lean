/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.ModelChecking.Preprocessing.NormalizedInputPreservation

/-! Exclusion of falsity in the current part of normalized judgements. -/

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

theorem normalizedReady_plain_not_false {φ : Formula Var}
    (h : predicateNormalizedReady (Predicate.plain φ : Predicate Clock Var)) :
    φ ≠ Formula.falsity := by
  intro he
  subst φ
  exact Formula.not_normalizedReady_falsity h

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

theorem normalizedReady_current_not_false {F : Section3.TransitionForm Clock Var}
    (hf : F.NormalizedReady) : Local.predicate (.plain Formula.falsity) ∉ F.current.locals := by
  intro hl
  exact Formula.not_normalizedReady_falsity (hf.1 _ hl)

end STLTableau.Section4.Finiteness
