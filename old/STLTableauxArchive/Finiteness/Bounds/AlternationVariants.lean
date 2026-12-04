/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Finiteness.Bounds.BoundedAlternation

/-! Unbounded witness predicates over the real line and the dual estimate on false samples. -/
namespace STLTableau.Section4.Finiteness.Alternation

/-- Unbounded eventuality is monotone backwards in its origin. -/
def EventuallyUnboundedAt (W : ℝ → Prop) (a t : ℝ) : Prop :=
  ∃ w, W w ∧ t + a ≤ w

theorem unbounded_backward (W : ℝ → Prop) (a x y : ℝ)
    (hxy : x ≤ y) (hy : EventuallyUnboundedAt W a y) :
    EventuallyUnboundedAt W a x := by
  obtain ⟨w, hw, hle⟩ := hy
  exact ⟨w, hw, by linarith⟩

/-- A false origin cannot be followed by a true origin for unbounded F. -/
theorem unbounded_no_false_then_true (W : ℝ → Prop) (a x y : ℝ)
    (hxy : x ≤ y) (hx : ¬ EventuallyUnboundedAt W a x) :
    ¬ EventuallyUnboundedAt W a y := fun hy => hx (unbounded_backward W a x y hxy hy)

variable {Var : Type*}

/-- Bounded G has the same bound on separated false samples, by duality. -/
theorem always_separated_false_samples_bound (σ : FiniteSignal Var)
    (I : BoundedTimeInterval) (φ : Formula Var) (u v : ℝ)
    (n : ℕ) (t z : ℕ → σ.Time)
    (ht : ∀ i ≤ n, u ≤ (t i).1 ∧ (t i).1 ≤ v)
    (hfalse : ∀ i ≤ n, ¬ σ.Satisfies (Formula.always (.bounded I) φ) (t i))
    (hbetween : ∀ i < n, (t i).1 < (z i).1 ∧ (z i).1 < (t (i + 1)).1)
    (htrue : ∀ i < n, σ.Satisfies (Formula.always (.bounded I) φ) (z i)) :
    n + 1 ≤ ⌈(v - u) / (I.upper - I.lower)⌉₊ + 2 := by
  classical
  apply eventually_separated_samples_bound σ I (.neg φ) u v n t z ht
  · intro i hi
    by_contra hn
    exact hfalse i hi hn
  · exact hbetween
  · intro i hi
    exact htrue i hi

end STLTableau.Section4.Finiteness.Alternation
