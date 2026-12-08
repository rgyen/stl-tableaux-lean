/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Tableau.Construction.Tableau

namespace STLTableau.Section4
open Section3
variable {Clock Var State : Type*}

namespace Trace

/-- A satisfied trace cannot take next steps beyond the terminal position. -/
theorem length_le_remaining (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (t : Trace Clock Var) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) (hs : t.holds σ P α k) :
    k.1 + t.length ≤ P.size + 1 := by
  induction t generalizing α k with
  | last S => have hk := k.isLt; simp only [length]; omega
  | step S t ih =>
      change _ ∧ (if hk : k.1 < P.size then _ else False) at hs
      by_cases hk : k.1 < P.size
      · simp only [dif_pos hk] at hs
        have h := ih _ _ hs.2
        change (k.1 + 1) + t.length ≤ P.size + 1 at h
        simp only [length]
        omega
      · simp only [dif_neg hk] at hs
        exact hs.2.elim

/-- A satisfied trace remains satisfied when local judgements are removed. -/
theorem holdsWith_mono {labels more : Section3.StateForm Clock Var → Set (Local Clock Var)}
    (hsub : ∀ S, labels S ⊆ more S)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (t : Trace Clock Var) :
    t.holdsWith more σ P α k → t.holdsWith labels σ P α k := by
  induction t generalizing α k with
  | last S =>
      simp only [holdsWith]
      exact fun h => ⟨h.1, fun l hl => h.2 l (hsub S hl)⟩
  | step S t ih =>
      simp only [holdsWith]
      intro h
      refine ⟨⟨h.1.1, fun l hl => h.1.2 l (hsub S hl)⟩, ?_⟩
      by_cases hk : k.1 < P.size
      · simp only [dif_pos hk]
        exact ih _ _ (by simpa only [dif_pos hk] using h.2)
      · simpa only [dif_neg hk] using h.2

/-- Semantic label equivalence lifts without changing guards or clock bindings. -/
theorem holdsWith_congr {labels more : Section3.StateForm Clock Var → Set (Local Clock Var)}
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (heq : ∀ S α k,
      (∀ l ∈ labels S, l.holds σ P α k) ↔ (∀ l ∈ more S, l.holds σ P α k))
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (t : Trace Clock Var) :
    t.holdsWith labels σ P α k ↔ t.holdsWith more σ P α k := by
  induction t generalizing α k with
  | last S =>
      simp only [holdsWith]
      exact and_congr Iff.rfl (heq S _ _)
  | step S t ih =>
      simp only [holdsWith]
      apply and_congr (and_congr Iff.rfl (heq S _ _))
      by_cases hk : k.1 < P.size
      · simp only [dif_pos hk]
        exact ih _ _
      · simp only [dif_neg hk]

end Trace

/-- An accepting run with a satisfied trace and no free clocks witnesses
recognition for every initial clock valuation. -/
theorem Tableau.recognizes_of_closed_trace (T : Tableau Clock Var State)
    (hfinite : ∀ s, (T.label s).Finite)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (p : Path Clock State) (hr : p.run T) (ha : p.accepting T)
    (hclosed : (p.trace T.label hfinite).freeClocks = ∅)
    (α : ClockValuation Clock)
    (hs : (p.trace T.label hfinite).holds σ P α ⟨0, by omega⟩) :
    T.recognizes hfinite σ P := by
  refine ⟨p, hr, ha, ?_⟩
  intro β
  exact ((p.trace T.label hfinite).holds_independent_of_initial_clocks
    σ P hclosed α β ⟨0, by omega⟩).1 hs

end STLTableau.Section4
