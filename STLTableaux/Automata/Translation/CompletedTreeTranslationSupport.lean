/-
Copyright (c) 2026 STLTableau contributors. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: STLTableau contributors
-/
import STLTableaux.Finiteness.Derivation.SimplifiedClosure
import STLTableaux.Automata.Translation.InitialTerminalSupport
import STLTableaux.ModelChecking.Preprocessing.NormalizedInputPreservation

/-! Preservation of normalized inputs and nonterminal labels along completed derivation trees. -/
namespace STLTableau.Section4.Finiteness
open Section3

namespace CompletedDerivation
open ResetTrimming
variable {Clock Var : Type*} [DecidableEq Clock]

omit [DecidableEq Clock] in
private theorem merge_guard_ready {R : ClockResetSet Clock} {c : Clock} {b : Marker}
    {J K : MixedJ Clock Var} (g : MergeGuard R c b J K) (h : judgementNormalizedReady J) :
    judgementNormalizedReady K := by
  cases g with
  | closed | fixed => exact h
  | free Γ _ => exact (withBoundaryGuard_normalizedReady _ _ _).mpr h

theorem Tree.normalizedReady {J H A : MixedJ Clock Var} (D : Tree J H A)
    (hi : judgementNormalizedReady J) : judgementNormalizedReady H := by
  induction D with
  | leaf => exact hi
  | conj _ _ ih ig => exact ⟨ih hi.1, ig hi.2⟩
  | reset _ _ ih => exact ih hi
  | structural he _ ih => exact ih (he.normalizedReady_iff.mp hi)
  | expandCtx hb _ _ _ ih => exact ⟨hi.1, ih ⟨hb.normalizedReady hi.1, hi.2⟩⟩
  | expandSolo hb _ _ _ ih => exact ⟨hi, ih (hb.normalizedReady hi)⟩
  | merge _ _ _ g _ ih => exact ih ⟨hi.1.1, merge_guard_ready g hi.2⟩
  | mergeOptional _ _ _ g _ ih => exact ih ⟨hi.1, trivial, merge_guard_ready g hi.2.2⟩
  | boundaryRequired _ _ _ _ ih =>
    exact ih ⟨hi.1.1, trivial, (withBoundaryGuard_normalizedReady _ _ _).mpr hi.2.2⟩
  | boundaryOptional _ _ _ _ ih =>
    exact ih ⟨hi.1, trivial, (withBoundaryGuard_normalizedReady _ _ _).mpr hi.2.2⟩
  | unusedReset _ _ _ _ _ ih => exact ih hi

omit [DecidableEq Clock] in
private theorem merge_guard_noStar {R : ClockResetSet Clock} {c : Clock} {b : Marker}
    {J K : MixedJ Clock Var} (g : MergeGuard R c b J K) (h : NoCurrentTerminal J) :
    NoCurrentTerminal K := by
  cases g with
  | closed | fixed => exact h
  | free Γ _ => exact (noCurrentTerminal_withBoundaryGuard _ _ _).mpr h

theorem Tree.noCurrentTerminal {J H A : MixedJ Clock Var} (D : Tree J H A)
    (hi : NoCurrentTerminal J) : NoCurrentTerminal H := by
  induction D with
  | leaf => exact hi
  | conj _ _ ih ig => exact ⟨ih hi.1, ig hi.2⟩
  | reset _ _ ih => exact ih hi
  | structural he _ ih => exact ih (he.noCurrentTerminal_iff.mp hi)
  | expandCtx hb _ _ _ ih => exact ⟨trivial, ih ⟨hb.noCurrentTerminal, hi.2⟩⟩
  | expandSolo hb _ _ _ ih => exact ⟨trivial, ih hb.noCurrentTerminal⟩
  | merge _ _ _ g _ ih => exact ih ⟨trivial, merge_guard_noStar g hi.2⟩
  | mergeOptional _ _ _ g _ ih => exact ih ⟨trivial, trivial, merge_guard_noStar g hi.2.2⟩
  | boundaryRequired _ _ _ _ ih => exact ih ⟨trivial, trivial,
      (noCurrentTerminal_withBoundaryGuard _ _ _).mpr hi.2.2⟩
  | boundaryOptional _ _ _ _ ih => exact ih ⟨trivial, trivial,
      (noCurrentTerminal_withBoundaryGuard _ _ _).mpr hi.2.2⟩
  | unusedReset _ _ _ _ _ ih => exact ih hi

end CompletedDerivation
end STLTableau.Section4.Finiteness
