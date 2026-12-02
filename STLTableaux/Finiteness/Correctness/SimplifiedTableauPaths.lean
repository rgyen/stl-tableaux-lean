/-
Copyright (c) 2026 STLTableau contributors. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: STLTableau contributors
-/
import STLTableaux.Finiteness.Derivation.SimplifiedClosure
import STLTableaux.Finiteness.Correctness.SimplifiedTableau
import STLTableaux.Finiteness.ClockAllocation.AllocatedSelectedPath
import STLTableaux.Closure.Normalization.FaithfulAlphaInvariant
import STLTableaux.Closure.Normalization.FaithfulAlphaStability

/-! Replay selected branches as completed derivations and recover admission after reset trimming. -/
namespace STLTableau.Section4.Finiteness
open Section3 ResetTrimming
local notation "StateForm" => Section3.StateForm
local notation "TransitionForm" => Section3.TransitionForm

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

theorem ResolvedCertificate.completed_admitted
    {M : StateForm Clock Var} {F : TransitionForm Clock Var}
    (C : ResolvedCertificate M F) (e : Equiv.Perm Clock) :
    CompletedDerivation.Admitted (trimState (M.rename e)) (trim (renameTransition e F)) := by
  have hJ : SafeNormalization (renameJudgement e C.input) (.ofState (M.rename e)) := by
    simpa only [rename_ofState] using C.input_safe.rename e
  have hH := C.full_safe.rename e
  have hA : SafeNormalization (renameJudgement e C.erased)
      (renameTransition e F).atomicProjection := by
    simpa only [rename_atomicProjection] using C.erased_safe.rename e
  have D := C.resolves.rename e
  exact CompletedDerivation.admitted_trim (.completed D.completedTree hJ hH hA)

end STLTableau.Section4.Finiteness
