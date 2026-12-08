/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Counterexamples.RawAccumulationRules
import STLTableaux.Semantics.Partitions.BoundaryPartition
import STLTableaux.Syntax.InputSyntax

/-! A fixed admitted formula and signals with arbitrarily long false prefixes.
Only the signal and its horizon change; the formula and timing lower bound do not. -/
namespace STLTableau.Section3.RawAccumulation.Delayed
open scoped STL

def atom : Formula Unit := .atom ⟨1, fun _ => (), fun x => x 0, .ge⟩
/-- The counterexample is admitted by the narrower normalized input grammar. -/
theorem root_normalized : (root atom).NormalizedReady :=
  .until (.eventually _ (.atom _)) (.atom _)

def signal (n : ℕ) : FiniteSignal Unit where
  horizon := (n : ℝ) + 3
  horizon_pos := by positivity
  value := fun t _ => t.val - ((n : ℝ) + 1)

@[simp] theorem atom_holds (n : ℕ) (t : (signal n).Time) :
    (signal n).Satisfies atom t ↔ (n : ℝ) + 1 ≤ t.val := by
  change t.val - ((n : ℝ) + 1) ≥ 0 ↔ _
  constructor <;> intro h <;> linarith

theorem eventual_holds (n : ℕ) (t : (signal n).Time) :
    (signal n).Satisfies (eventual atom) t ↔ t.val < (n : ℝ) + 2 := by
  rw [eventual, FiniteSignal.satisfies_eventually_iff]
  simp only [TimeInterval.mem_translate, TimeInterval.mem_unbounded, NNReal.coe_one]
  constructor
  · rintro ⟨u, hu, _⟩
    have hut := u.property.2
    change u.val < (n : ℝ) + 3 at hut
    linarith
  · intro ht
    let u : (signal n).Time := ⟨max ((n : ℝ) + 1) (t.val + 1), by
      constructor
      · exact le_trans (by positivity) (le_max_left _ _)
      · change max ((n : ℝ) + 1) (t.val + 1) < (n : ℝ) + 3
        exact max_lt (by linarith) (by linarith)⟩
    refine ⟨u, ?_, (atom_holds n u).2 (le_max_left _ _)⟩
    have := le_max_right ((n : ℝ) + 1) (t.val + 1)
    change 1 ≤ max ((n : ℝ) + 1) (t.val + 1) - t.val
    linarith

theorem root_holds (n : ℕ) (t : (signal n).Time) :
    (signal n).Satisfies (root atom) t ↔ t.val < (n : ℝ) + 2 := by
  change (∃ u : (signal n).Time, u.val ∈ (TimeInterval.unbounded 0).translate t.val ∧
    (signal n).Satisfies atom u ∧
    ∀ v : (signal n).Time, t.val ≤ v.val → v.val ≤ u.val →
      (signal n).Satisfies (eventual atom) v) ↔ _
  simp only [TimeInterval.mem_translate, TimeInterval.mem_unbounded, NNReal.coe_zero]
  constructor
  · rintro ⟨u, hu, _, hv⟩
    exact (eventual_holds n t).1 (hv t le_rfl (by linarith))
  · intro ht
    let u : (signal n).Time := ⟨max ((n : ℝ) + 1) t.val, by
      constructor
      · exact le_trans (by positivity) (le_max_left _ _)
      · change max ((n : ℝ) + 1) t.val < (n : ℝ) + 3
        exact max_lt (by linarith) (by linarith)⟩
    refine ⟨u, ?_, (atom_holds n u).2 (le_max_left _ _), ?_⟩
    · have := le_max_right ((n : ℝ) + 1) t.val
      change 0 ≤ max ((n : ℝ) + 1) t.val - t.val
      linarith
    · intro v _ hv
      apply (eventual_holds n v).2
      have hu : max ((n : ℝ) + 1) t.val < (n : ℝ) + 2 :=
        max_lt (by linarith) ht
      exact hv.trans_lt hu

private def boundaries (n : ℕ) (i : Fin (n + 4)) : ℝ := i.val
private theorem boundaries_mono (n : ℕ) : StrictMono (boundaries n) := by
  intro i j hij
  change (i.val : ℝ) < (j.val : ℝ)
  exact_mod_cast hij

def partition (n : ℕ) : IntervalPartition (signal n).domain :=
  { IntervalPartition.ofBoundaries (n := n + 3) (boundaries n) (boundaries_mono n) with
    covers := by
      simpa [boundaries, FiniteSignal.domain, signal] using
        (IntervalPartition.ofBoundaries (n := n + 3) (boundaries n) (boundaries_mono n)).covers }

@[simp] theorem partition_size (n : ℕ) : (partition n).size = n + 3 := rfl

@[simp] theorem piece_mem (n : ℕ) (i : Fin (partition n).size) (t : ℝ) :
    t ∈ (partition n).interval i ↔ (i.val : ℝ) ≤ t ∧ t < (i.val : ℝ) + 1 := by
  simp [partition, IntervalPartition.ofBoundaries, boundaries, MarkedInterval.mem_iff,
    Marker.Includes]

private theorem subformulas {ψ : Formula Unit} (h : ψ ≼ root atom) :
    ψ = root atom ∨ ψ = eventual atom ∨ ψ = atom ∨ ψ = .truth := by
  cases h with
  | refl => exact Or.inl rfl
  | until_left h =>
    cases h with
    | refl => exact Or.inr (Or.inl rfl)
    | until_left h => cases h; exact Or.inr (Or.inr (Or.inr rfl))
    | until_right h => cases h; exact Or.inr (Or.inr (Or.inl rfl))
  | until_right h => cases h; exact Or.inr (Or.inr (Or.inl rfl))

theorem partition_stable (n : ℕ) : (signal n).StablePartition (root atom) (partition n) := by
  intro i ψ hψ u v hu hv
  have hu := (piece_mem n i u.val).1 hu
  have hv := (piece_mem n i v.val).1 hv
  rcases subformulas hψ with rfl | rfl | rfl | rfl
  · rw [root_holds, root_holds]
    by_cases hi : i.val < n + 2
    · have hi' : (i.val : ℝ) + 1 ≤ (n : ℝ) + 2 := by exact_mod_cast hi
      constructor <;> intro _ <;> linarith
    · have hi' : (n : ℝ) + 2 ≤ (i.val : ℝ) := by exact_mod_cast (Nat.le_of_not_gt hi)
      constructor <;> intro h <;> linarith
  · rw [eventual_holds, eventual_holds]
    by_cases hi : i.val < n + 2
    · have hi' : (i.val : ℝ) + 1 ≤ (n : ℝ) + 2 := by exact_mod_cast hi
      constructor <;> intro _ <;> linarith
    · have hi' : (n : ℝ) + 2 ≤ (i.val : ℝ) := by exact_mod_cast (Nat.le_of_not_gt hi)
      constructor <;> intro h <;> linarith
  · rw [atom_holds, atom_holds]
    by_cases hi : i.val < n + 1
    · have hi' : (i.val : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast hi
      constructor <;> intro h <;> linarith
    · have hi' : (n : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast (Nat.le_of_not_gt hi)
      constructor <;> intro _ <;> linarith
  · simp

theorem initially_satisfied (n : ℕ) :
    (signal n).Satisfies (root atom) ⟨0, le_rfl, (signal n).horizon_pos⟩ := by
  apply (root_holds n _).2
  simp only
  positivity

theorem atom_false_prefix (n : ℕ) (j : ℕ) (hj : j < n) (hjP : j < (partition n).size)
    (α : ClockValuation Nat) :
    ¬ Judgement.holds (signal n) (partition n) α ⟨j, by omega⟩ (.predicate (.plain atom)) := by
  intro hs
  let t : (signal n).Time := ⟨j, by
    constructor
    · positivity
    · change (j : ℝ) < (n : ℝ) + 3
      exact_mod_cast (show j < n + 3 by omega)⟩
  have ht : t.val ∈ (partition n).interval ⟨j, hjP⟩ := by
    rw [piece_mem]
    exact ⟨le_rfl, by dsimp [t]; linarith⟩
  simp only [Judgement.holds, dif_pos hjP] at hs
  have hf := hs t ht
  have ha := (atom_holds n t).1 hf
  have hj' : (j : ℝ) < (n : ℝ) := by exact_mod_cast hj
  dsimp [t] at ha
  linarith

end STLTableau.Section3.RawAccumulation.Delayed
