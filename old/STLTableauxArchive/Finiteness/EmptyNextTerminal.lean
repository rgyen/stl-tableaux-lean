/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.Derivation.DerivationRelation
import STLTableaux.Finiteness.Derivation.EmptyStateCompletion
import STLTableaux.Finiteness.Derivation.NextInputNormalization

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

theorem Derives.empty_locals_terminal [DecidableEq Clock] {J : MixedJ Clock Var}
    {N : Section3.StateForm Clock Var} (h : SafeNormalization J (.ofState N)) (he : N.locals = ∅) :
    Derives N (.ofState N) := by
  have hz := h.weight_zero_of_locals_empty he
  exact .resolved (PendingCompletionBase.resolve_zero J hz) h h
    (PendingCompletionBase.erased_safe J hz h)

/-- In particular the actual next-input certificate suffices for the empty
case; neither guards nor unused reset assignments are discarded. -/
theorem Derives.empty_next_terminal [DecidableEq Clock] {J : MixedJ Clock Var}
    {F : Section3.TransitionForm Clock Var} (h : SafeNormalization J F)
    {N : Section3.StateForm Clock Var} (hn : F.nextPart = some N) (he : N.locals = ∅) :
    Derives N (.ofState N) := by
  obtain ⟨K,hK⟩ := h.next_input hn
  exact .empty_locals_terminal hK he

end STLTableau.Section4.Finiteness
