/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Expansion.RawBranchwiseRank

/-! The paper's two separate termination arguments: first-appearance rank
reaches zero; a finite, satisfied open-predicate search then closes a selected
transition. Rank zero never means that its retained predicates are atomic.
All levels, paths, and common extensions here use literal raw rule instances. -/
namespace STLTableau.Section3
open BranchwiseExpansion
variable {Clock Var : Type*} [DecidableEq Clock]

namespace ConcreteMixed

/-- Raw C.15 at or above any specified level, hence also the first zero-rank
level. Stuttering pads closed outputs; it is not part of the open search. -/
theorem all_closures_mem_literal_level_above (F : TransitionForm Clock Var) (k : ℕ)
    (hp : (literalCurrent F).Nonempty) :
    ∀ U, catalogue.IsClosure F U →
      U ∈ literalExpansionLevel F (k + FaithfulClosure.rank catalogue F) := by
  intro U hc
  obtain ⟨p, hp⟩ := hp
  have hm := all_closures_mem_literal_level_at_potential F U hc
  have pad : ∀ j, U ∈ literalExpansionLevel F
      (FaithfulClosure.rank catalogue F + j) := by
    intro j
    induction j with
    | zero => exact hm
    | succ j ih =>
      have hpU := hc.extension.current.locals hp
      exact ⟨U, ih, p, hpU, Or.inl ⟨hc.closed p hpU, rfl⟩⟩
  simpa only [Nat.add_comm] using pad k

/-- C.15 in its first-zero-rank form, without alpha levels or finite branching.
The first-zero condition handles the empty-input case, which cannot stutter. -/
theorem all_closures_mem_literal_level_at_first_rank_zero [Infinite Clock]
    (F : TransitionForm Clock Var) (k : ℕ) (_hz : literalLevelRank F k = 0)
    (hfirst : ∀ i < k, 0 < literalLevelRank F i) :
    ∃ N ≥ k, ∀ U, catalogue.IsClosure F U → U ∈ literalExpansionLevel F N := by
  classical
  by_cases hp : (literalCurrent F).Nonempty
  · exact ⟨k + FaithfulClosure.rank catalogue F, Nat.le_add_right k _,
      all_closures_mem_literal_level_above F k hp⟩
  · have he := Set.not_nonempty_iff_eq_empty.mp hp
    have hz0 : literalLevelRank F 0 = 0 := by
      simp [literalLevelRank, rank, he]
    have hk : k = 0 := by
      by_contra hn
      have := hfirst 0 (Nat.pos_of_ne_zero hn)
      omega
    subst k
    refine ⟨FaithfulClosure.rank catalogue F, Nat.zero_le _, ?_⟩
    exact all_closures_mem_literal_level_at_potential F

end ConcreteMixed

namespace RawClosure

/-- Projection to exact levels also records the quantitative bound on actual
open steps. No closed-state padding is counted in this path. -/
theorem PreservingPath.literal_level {σ : FiniteSignal Var}
    {P : IntervalPartition σ.domain} {α : ClockValuation Clock}
    {j : STLTableau.Judgement.Position P} {F H : TransitionForm Clock Var}
    (path : PreservingPath σ P α j F H) :
    ∃ n, H ∈ ConcreteMixed.literalExpansionLevel F n ∧
      FaithfulClosure.rank ConcreteMixed.catalogue H + n ≤
        FaithfulClosure.rank ConcreteMixed.catalogue F := by
  induction path with
  | nil F => exact ⟨0, rfl, le_rfl⟩
  | cons hp ho hs _ _ _ _ ih =>
    obtain ⟨n, hn, hb⟩ := ih
    have hd := ConcreteMixed.branchwise_open_potential_decrease hp ho hs.expansion
    have append : ∀ {A G H : TransitionForm Clock Var} {n : ℕ}
        {p : Predicate Clock Var}, p ∈ ConcreteMixed.literalCurrent A →
        ConcreteMixed.catalogue.BranchwisePExpansion p A G →
        H ∈ ConcreteMixed.literalExpansionLevel G n →
        H ∈ ConcreteMixed.literalExpansionLevel A (n + 1) := by
      intro A G H n p hp he hm
      induction n generalizing H with
      | zero => have hHG : H = G := hm; subst H; exact ⟨A, rfl, p, hp, he⟩
      | succ n ih =>
        obtain ⟨A, hA, q, hq, ha⟩ := hm
        exact ⟨A, ih hA, q, hq, ha⟩
    exact ⟨n + 1, append hp hs.expansion hn, by omega⟩

theorem PreservingPath.trans {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {j : STLTableau.Judgement.Position P}
    {F G H : TransitionForm Clock Var}
    (a : PreservingPath σ P α j F G) (b : PreservingPath σ P α j G H) :
    PreservingPath σ P α j F H := by
  induction a with
  | nil => exact b
  | cons hp ho hs hsat hinv hstable _ ih =>
    exact .cons hp ho hs hsat hinv hstable (ih b)

/-- At rank zero the pool is fixed, but a non-atomic open predicate can still
need expansion. The separate potential argument constructs a finite path,
preserving fresh names, separation and all semantic invariants. -/
theorem rank_zero_satisfied_closed_extension [Infinite Clock]
    (F G : TransitionForm Clock Var) (k : ℕ)
    (hz : ConcreteMixed.literalLevelRank F k = 0)
    (hG : G ∈ ConcreteMixed.literalExpansionLevel F k) (good : Good G)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (j : STLTableau.Judgement.Position P)
    (hs : G.holds σ P α j) (hi : G.EvaluatedInvariant σ P α j)
    (hst : G.UnderlyingStable σ P) :
    ∃ H n, PreservingPath σ P α j G H ∧ ConcreteMixed.catalogue.IsClosed H ∧
      Good H ∧ H.holds σ P α j ∧ H.EvaluatedInvariant σ P α j ∧
      H.UnderlyingStable σ P ∧
      n ≤ FaithfulClosure.rank ConcreteMixed.catalogue G ∧
      H ∈ ConcreteMixed.literalExpansionLevel F (k + n) ∧
      ConcreteMixed.literalCurrent H ⊆ ConcreteMixed.literalLabels F k := by
  obtain ⟨H, path, hc, hg, hh, hiH, hstH⟩ :=
    satisfied_closed_extension G good σ P α j hs hi hst
  obtain ⟨n, hn, hb⟩ := path.literal_level
  have append : ∀ {H : TransitionForm Clock Var} {n : ℕ},
      H ∈ ConcreteMixed.literalExpansionLevel G n →
      H ∈ ConcreteMixed.literalExpansionLevel F (k + n) := by
    intro H n hn
    induction n generalizing H with
    | zero => have he : H = G := hn; subst H; exact hG
    | succ n ih =>
      obtain ⟨A, hA, p, hp, ha⟩ := hn
      exact ⟨A, ih hA, p, hp, ha⟩
  have hH := append hn
  exact ⟨H, n, path, hc, hg, hh, hiH, hstH, by omega, hH,
    fun p hp => ConcreteMixed.literal_labels_subset_of_rank_zero hz n ⟨H, hH, hp⟩⟩

/-- Follow satisfied fresh steps to a prescribed depth, stopping earlier if
already closed. This does not assume arbitrary raw transitions admit a step. -/
theorem preserving_prefix_or_closed [Infinite Clock]
    (F : TransitionForm Clock Var) (good : Good F) (k : ℕ)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (j : STLTableau.Judgement.Position P)
    (hs : F.holds σ P α j) (hi : F.EvaluatedInvariant σ P α j)
    (hst : F.UnderlyingStable σ P) :
    ∃ G i, i ≤ k ∧ PreservingPath σ P α j F G ∧
      G ∈ ConcreteMixed.literalExpansionLevel F i ∧ Good G ∧
      G.holds σ P α j ∧ G.EvaluatedInvariant σ P α j ∧ G.UnderlyingStable σ P ∧
      (i = k ∨ ConcreteMixed.catalogue.IsClosed G) := by
  induction k with
  | zero => exact ⟨F, 0, le_rfl, .nil F, rfl, good, hs, hi, hst, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨G, i, hik, path, hG, hg, hsat, hinv, hstable, hstop⟩ := ih
    by_cases hc : ConcreteMixed.catalogue.IsClosed G
    · exact ⟨G, i, by omega, path, hG, hg, hsat, hinv, hstable, Or.inr hc⟩
    · have he : i = k := hstop.resolve_right hc
      have hopen := hc
      unfold ClosureCatalogue.IsClosed at hopen
      push Not at hopen
      obtain ⟨p, hp, ho⟩ := hopen
      obtain ⟨U, step, hu, hus, hui, hust, _⟩ :=
        exists_preserving_fresh_step G hg p hp ho σ P α j hsat hinv hstable
      exact ⟨U, i + 1, by omega,
        path.trans (.cons hp ho step hus hui hust (.nil U)),
        ⟨G, hG, p, hp, step.expansion⟩, hu, hus, hui, hust, Or.inl (by omega)⟩

/-- The main-text order: eventual zero of syntactic first appearances, a
satisfied prefix to that stage (or earlier closure), then finite continuation.
The conclusion has exactly the premises of raw closure completeness. -/
theorem satisfied_closed_extension_via_rank_zero [Infinite Clock]
    (F : TransitionForm Clock Var) (good : Good F)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (j : STLTableau.Judgement.Position P)
    (hs : F.holds σ P α j) (hi : F.EvaluatedInvariant σ P α j)
    (hst : F.UnderlyingStable σ P) :
    ∃ H, PreservingPath σ P α j F H ∧ ConcreteMixed.catalogue.IsClosed H ∧
      Good H ∧ H.holds σ P α j ∧ H.EvaluatedInvariant σ P α j ∧ H.UnderlyingStable σ P := by
  obtain ⟨k, hz, _⟩ := ConcreteMixed.literal_first_rank_zero F
  obtain ⟨G, i, _, pre, hG, hg, hsat, hinv, hstable, hstop⟩ :=
    preserving_prefix_or_closed F good k σ P α j hs hi hst
  rcases hstop with rfl | hc
  · obtain ⟨H, n, tail, hc, hh⟩ := rank_zero_satisfied_closed_extension F G i
      hz hG hg σ P α j hsat hinv hstable
    exact ⟨H, pre.trans tail, hc, hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩
  · exact ⟨G, pre, hc, hg, hsat, hinv, hstable⟩

/-- Minimal restriction after the two-stage construction; no source clock or
syntactic subsumption is changed. -/
theorem satisfied_closure_exists_via_rank_zero [Infinite Clock]
    (F : TransitionForm Clock Var) (good : Good F)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (j : STLTableau.Judgement.Position P)
    (hs : F.holds σ P α j) (hi : F.EvaluatedInvariant σ P α j)
    (hst : F.UnderlyingStable σ P) :
    ∃ U H, ConcreteMixed.catalogue.IsClosure F U ∧ Good U ∧
      U.holds σ P α j ∧ U.EvaluatedInvariant σ P α j ∧ U.UnderlyingStable σ P ∧
      PreservingPath σ P α j F H ∧ ConcreteMixed.catalogue.IsClosed H ∧
      SyntacticallySubsumed U H := by
  obtain ⟨H, path, hcH, goodH, hsH, hiH, hstH⟩ :=
    satisfied_closed_extension_via_rank_zero F good σ P α j hs hi hst
  obtain ⟨U, hcU, hUH⟩ := ConcreteMixed.catalogue.exists_minimal_closed_extension_below
    path.extension hcH
  have goodU : Good U :=
    ⟨ready_mono hUH goodH.ready, separated_mono hUH.current.locals goodH.current,
      nextSeparated_mono hUH goodH.next,
      fun p hp ho => False.elim (ho (hcU.closed p hp))⟩
  exact ⟨U, H, hcU, goodU, hUH.sound σ P α j hsH,
    hUH.evaluatedInvariant σ P α j hiH, hUH.underlyingStable σ P hstH, path, hcH, hUH⟩

end RawClosure
end STLTableau.Section3
