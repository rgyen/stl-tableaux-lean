/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Closure.Residual.Closure
import STLTableauxArchive.Closure.Residual.ResidualExpansionRanking

/-! Auxiliary rank and rule-closed step lemmas for the residual expansion relation. -/
namespace STLTableau.ExpansionRules
open scoped STL
variable {Clock Var : Type*}

theorem PExpansion.refl_of_ruleClosed {E : ExpansionRules Clock Var}
    {p : IntervalPredicate Clock Var} {Φ : TransitionForm Clock Var}
    (h : E.RuleClosedFor Φ p) : E.PExpansion p Φ Φ := by
  exact ⟨h.1, Or.inl ⟨h, rfl⟩⟩

theorem PExpansion.eq_of_source_ruleClosed {E : ExpansionRules Clock Var}
    {p : IntervalPredicate Clock Var} {Φ Φ' : TransitionForm Clock Var}
    (h : E.PExpansion p Φ Φ') (hc : E.RuleClosedFor Φ p) : Φ' = Φ := by
  rcases h.2 with h | h
  · exact h.2
  · exact (h.1 hc).elim

theorem mem_rank_iff {E : ExpansionRules Clock Var}
    {Φ : TransitionForm Clock Var} {n : ℕ} :
    n ∈ E.rank Φ ↔ ∃ p, Judgement.predicate p ∈ Φ.current.locals ∧
      ¬ E.RuleClosedFor Φ p ∧ p.complexity = n := by
  classical
  rw [rank, Multiset.mem_filterMap]
  constructor
  · rintro ⟨J, hJ, hentry⟩
    have hJ' : J ∈ Φ.current.locals :=
      Φ.current.locals_finite.mem_toFinset.mp hJ
    cases J with
    | predicate p =>
        simp only [rankEntry] at hentry
        split at hentry
        · contradiction
        · simp only [Option.some.injEq] at hentry
          exact ⟨p, hJ', by assumption, hentry⟩
    | terminal | clock | leftMarker | next | reset | conj =>
        simp [rankEntry] at hentry
  · rintro ⟨p, hp, hopen, rfl⟩
    have hp' : Judgement.predicate p ∈ Φ.current.locals_finite.toFinset :=
      Φ.current.locals_finite.mem_toFinset.mpr hp
    refine ⟨Judgement.predicate p, hp', ?_⟩
    simp [rankEntry, hopen]

theorem rank_eq_zero_iff_closed {E : ExpansionRules Clock Var}
    {Φ : TransitionForm Clock Var} : E.rank Φ = 0 ↔ E.IsClosed Φ := by
  constructor
  · intro hrank p hp
    by_contra hopen
    have hmem : p.complexity ∈ E.rank Φ :=
      mem_rank_iff.mpr ⟨p, hp, hopen, rfl⟩
    rw [hrank] at hmem
    simp at hmem
  · intro hclosed
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro n hmem
    obtain ⟨p, hp, hopen, _⟩ := mem_rank_iff.mp hmem
    exact hopen (hclosed p hp)

theorem PExpansion.source_complexity_mem_rank
    {E : ExpansionRules Clock Var} {p : IntervalPredicate Clock Var}
    {Φ Φ' : TransitionForm Clock Var}
    (hopen : ¬ E.RuleClosedFor Φ p) (hexp : E.PExpansion p Φ Φ') :
    p.complexity ∈ E.rank Φ :=
  mem_rank_iff.mpr ⟨p, hexp.1, hopen, rfl⟩

theorem PExpansion.target_predicate_closed
    {E : ExpansionRules Clock Var} {p : IntervalPredicate Clock Var}
    {Φ Φ' : TransitionForm Clock Var} (hexp : E.PExpansion p Φ Φ') :
    E.RuleClosedFor Φ' p :=
  hexp.target_ruleClosed

/-- The elementwise core of the multiset rank-decrease argument: every rank contribution
after expansion either already occurred before expansion, or is strictly
smaller than than the removed contribution of `p`. -/
theorem PExpansion.rank_member_classification
    {E : ExpansionRules Clock Var} {p : IntervalPredicate Clock Var}
    {Φ Φ' : TransitionForm Clock Var}
    (hopen : ¬ E.RuleClosedFor Φ p) (hexp : E.PExpansion p Φ Φ')
    {n : ℕ} (hn : n ∈ E.rank Φ') :
    n ∈ E.rank Φ ∨ n < p.complexity := by
  obtain ⟨q, hq', hqopen, hqcomp⟩ := mem_rank_iff.mp hn
  by_cases hq : Judgement.predicate q ∈ Φ.current.locals
  · left
    apply mem_rank_iff.mpr
    refine ⟨q, hq, ?_, hqcomp⟩
    intro hqclosed
    exact hqopen (hqclosed.mono hexp.extension)
  · right
    rw [← hqcomp]
    exact hexp.localExpansionShape hopen hq' hq

end STLTableau.ExpansionRules
