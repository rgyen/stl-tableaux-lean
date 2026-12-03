/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Closure.Expansion.BranchwiseRankCore

/-! Auxiliary results on label monotonicity, child recurrence, and rank attainment. -/
namespace STLTableau.Section3.BranchwiseExpansion

variable {State Pred : Type*}
variable {Step : Pred → State → State → Prop} {current : State → Set Pred}
variable {complexity : Pred → ℕ} {initial : State}

theorem labels_succ_mono
    (hkeep : ∀ ⦃p s t⦄, Step p s t → current s ⊆ current t)
    (hexists : ∀ ⦃p s⦄, p ∈ current s → ∃ t, Step p s t) (i : ℕ) :
    labels Step current initial i ⊆ labels Step current initial (i + 1) := by
  rintro q ⟨s, hs, hq⟩
  obtain ⟨t, ht⟩ := hexists hq
  exact ⟨t, ⟨s, hs, q, hq, ht⟩, hkeep ht hq⟩

theorem labels_mono
    (hkeep : ∀ ⦃p s t⦄, Step p s t → current s ⊆ current t)
    (hexists : ∀ ⦃p s⦄, p ∈ current s → ∃ t, Step p s t) :
    Monotone (labels Step current initial) :=
  monotone_nat_of_le_succ (labels_succ_mono hkeep hexists)

/-- Separate the upper inclusion (every novelty is a child) from the replay
property (a child of a predicate one level earlier is already present).
This avoids requiring an exact set identity when proving the bridge. -/
theorem freshProvenance_of_children (children : Pred → Set Pred)
    (hnext : ∀ i, ∀ q ∈ fresh Step current initial (i + 1),
      ∃ p ∈ labels Step current initial i, q ∈ children p)
    (hreplay : ∀ i, ∀ p ∈ labels Step current initial i,
      children p ⊆ labels Step current initial (i + 1))
    (hcomplex : ∀ ⦃p q⦄, q ∈ children p → complexity q < complexity p) :
    FreshProvenance Step current complexity initial := by
  intro i q hq
  obtain ⟨p, hp, hchild⟩ := hnext i q hq
  refine ⟨p, ?_, hcomplex hchild⟩
  cases i with
  | zero => exact hp
  | succ i =>
    exact ⟨hp, fun hold => (mem_fresh_succ.mp hq).2 (hreplay i p hold hchild)⟩

/-- In particular, a context-independent exact child recurrence suffices. -/
theorem freshProvenance_of_recurrence (children : Pred → Set Pred)
    (hrec : ∀ i, labels Step current initial (i + 1) =
      labels Step current initial i ∪ ⋃ p ∈ labels Step current initial i, children p)
    (hcomplex : ∀ ⦃p q⦄, q ∈ children p → complexity q < complexity p) :
    FreshProvenance Step current complexity initial := by
  refine freshProvenance_of_children children ?_ ?_ hcomplex
  · intro i q hq
    obtain ⟨hnew, hold⟩ := mem_fresh_succ.mp hq
    rw [hrec] at hnew
    have hchild := hnew.resolve_left hold
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hchild
    obtain ⟨hpl, hpq⟩ := Set.mem_iUnion.mp hp
    exact ⟨p, hpl, hpq⟩
  · intro i p hp q hq
    rw [hrec]
    apply Or.inr
    exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, hq⟩⟩

theorem rank_attained {i N : ℕ}
    (hbound : ∀ p ∈ fresh Step current initial i, complexity p ≤ N)
    (hne : (fresh Step current initial i).Nonempty) :
    ∃ p ∈ fresh Step current initial i, complexity p = rank Step current complexity initial i :=
  Nat.sSup_mem (hne.image complexity) ⟨N, by rintro n ⟨p, hp, rfl⟩; exact hbound p hp⟩

end STLTableau.Section3.BranchwiseExpansion
