/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.ClockAllocation.TypedRootPath
import STLTableauxArchive.Finiteness.SatisfiedDerivesRun

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]

/-- Starting from an arbitrary satisfied revised accepting run, construct the
actual finite-tableau path on the same signal/partition, valid for all valuations. -/
theorem finiteRootTableau_accepting_path_of_revised_run
    (X : Set Var) (Q₀ : Set Clock) (root : Formula Var) (hReady : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (hStable : σ.StablePartition root P) (p : Path Clock (Section3.TransitionForm Clock Var))
    (hr : p.run (JudgementTableau.tableau X Q₀ (plainInitialState (Clock := Clock) root) Derives))
    (ha : p.accepting (JudgementTableau.tableau X Q₀ (plainInitialState (Clock := Clock) root) Derives))
    (hs : (JudgementTableau.fullTrace p).holds σ P α ⟨0,by omega⟩) :
    ∃q : Path Clock (Section3.TransitionForm Clock Var),
      q.run (finiteRootTableau (Clock := Clock) X root) ∧
      q.accepting (finiteRootTableau (Clock := Clock) X root) ∧
      ∀β : ClockValuation Clock,(JudgementTableau.fullTrace q).holds σ P β ⟨0,by omega⟩ :=
  finiteRootTableau_accepting_path_of_formula X root hReady σ P α hStable
    (formula_of_satisfied_derives_run X Q₀ root σ P α p hr ha hs)

end STLTableau.Section4.Finiteness
