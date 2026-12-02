/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Correctness.RawFiniteClockAllocation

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

/-- A fixed preselected pool contains the actual minimal closure. Existing
reset assignments are kept exactly, not merely up to clock equivalence. -/
example (Q : Finset Nat) (F : TransitionForm Nat Unit) (good : RawClosure.Good F)
    (hF : F.allClocks ⊆ (Q : Set Nat))
    (hb : F.allClocks_finite.toFinset.card +
      FaithfulClosure.rank ConcreteMixed.catalogue F ≤ Q.card)
    (σ : FiniteSignal Unit) (P : IntervalPartition σ.domain)
    (α : ClockValuation Nat) (k : STLTableau.Judgement.Position P)
    (hs : F.holds σ P α k) (hi : F.EvaluatedInvariant σ P α k)
    (hst : F.UnderlyingStable σ P) :
    ∃ U, ConcreteMixed.catalogue.IsClosure F U ∧ U.allClocks ⊆ (Q : Set Nat) ∧
      U.holds σ P α k ∧
      (∀ c a, F.current.resets.value c = some a → U.current.resets.value c = some a) := by
  obtain ⟨U, H, hc, _, hu, _, _, hUQ, _⟩ :=
    RawClosure.satisfied_closure_within Q F good hF hb σ P α k hs hi hst
  exact ⟨U, hc, hUQ, hu, hc.extension.current.resets⟩

end STLTableau.Section3
