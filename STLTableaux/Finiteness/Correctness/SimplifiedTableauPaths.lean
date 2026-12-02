/-
Copyright (c) 2026 STLTableau contributors. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: STLTableau contributors
-/
import STLTableaux.Finiteness.Derivation.CompletedDerivation
import STLTableaux.Finiteness.Correctness.SimplifiedTableau
import STLTableaux.Finiteness.ClockAllocation.AllocatedSelectedPath
import STLTableaux.Closure.Normalization.FaithfulAlphaInvariant
import STLTableaux.Closure.Normalization.FaithfulAlphaStability

/-! Replay selected resolution steps as completed derivation trees. -/
namespace STLTableau.Section4.Finiteness
open Section3

variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]

/-- Replay the selected expansion using the completion rules. At a boundary
merge, an opening branch supplies the `↑` form with its left clock reset to zero. -/
noncomputable def Resolve.completedTree {J H A : MixedJ Clock Var} (D : Resolve J H A) :
    CompletedDerivation.Tree J H A := by
  induction D with
  | leaf h => exact .leaf h
  | conj _ _ ih ig => exact .conj ih ig
  | reset R _ ih => exact .reset R ih
  | structural h _ ih => exact .structural h ih
  | expandCtx hb hn hf _ ih => exact .expandCtx hb hn hf ih
  | expandSolo hb hn hf _ ih => exact .expandSolo hb hn hf ih
  | @boundaryRequired c d m ℓ kind I φ Γ H A frozen hdΓ _ ih =>
      exact .boundaryRequired frozen.distinct
        (CompletedDerivation.opening_exists c d ℓ kind I φ Γ) hdΓ ih
  | @boundaryOptional c d m ℓ kind I φ Γ H A frozen hdΓ _ ih =>
      exact .boundaryOptional frozen.distinct
        (CompletedDerivation.opening_exists c d ℓ kind I φ Γ) hdΓ ih
  | unusedReset d v hdJ hdH _ ih => exact .unusedReset d v hdJ hdH ih

end STLTableau.Section4.Finiteness
