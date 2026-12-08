/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Expansion.RawBranchwiseRank

namespace STLTableau.Section3

/-- The raw rank statements cover arbitrary initial transitions, with no
readiness, semantic satisfaction or separation restriction. -/
example (F : TransitionForm Nat Unit) (i : ℕ)
    (hi : 0 < ConcreteMixed.literalLevelRank F i) :
    ConcreteMixed.literalLevelRank F (i+1) < ConcreteMixed.literalLevelRank F i :=
  ConcreteMixed.literal_rank_decrease F i hi

example (F : TransitionForm Nat Unit) :
    ∃ k, ∀ i ≥ k, ConcreteMixed.literalLevelRank F i = 0 :=
  ConcreteMixed.literal_rank_eventually_zero F

/-- Infinite schemas do not make a finite-rank level syntactically finite. -/
example (F : TransitionForm Nat Unit) (hf : F.allClocks = ∅)
    (m : Marker) (k : TemporalKind) (I : TimeInterval) (φ : Formula Unit)
    (hp : Local.predicate (.plain
      (STLTableau.Section4.Finiteness.timedFormula k I φ)) ∈ F.current.locals) :
    (ConcreteMixed.literalLabels F 1).Infinite :=
  ConcreteMixed.literal_first_level_infinite F hf m k I φ hp

end STLTableau.Section3
