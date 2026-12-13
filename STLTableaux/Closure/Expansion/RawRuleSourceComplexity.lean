/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableaux.Closure.Correctness.MixedConcreteClosure

/-! Predicate complexity for an open rule in the raw catalogue. -/
namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace ConcreteMixed

private theorem finite_branch_source_pos [DecidableEq Clock]
    {p : IntervalPredicate Clock Var} {R : ExpansionRule Clock Var}
    (hr : STLTableau.ConcreteRule p R) : 0 < (Predicate.ofFinite p).complexity := by
  cases hr <;>
    simp [Predicate.ofFinite,Predicate.complexity,Predicate.formulaComplexity,
      Formula.or,Formula.release,Formula.eventually,Formula.always,Formula.untimedUntil]

theorem branch_source_pos [DecidableEq Clock]
    {p : Predicate Clock Var} {Λ : ClockResetSet Clock} {B : TransitionForm Clock Var}
    (hb : catalogue.Branch p Λ B) : 0 < p.complexity := by
  rcases hb with h | h | h
  · obtain ⟨p₀,E,raw,F,rfl,hr,hm,hn,hF⟩ := h
    exact finite_branch_source_pos hr
  · obtain ⟨p₀,Bs,raw,F,rfl,hr,hm,hn,hF⟩ := h
    cases p₀ <;> simp [Predicate.ofUnbounded,Predicate.complexity]
  · obtain ⟨c,m,kind,a,φ,F,rfl,hn,hF⟩ := h
    cases kind <;>
      simp [Predicate.complexity,Predicate.formulaComplexity,UnboundedClocked.formula,
        Formula.eventually,Formula.always]

theorem unclosed_source_pos [DecidableEq Clock]
    (F : TransitionForm Clock Var) (p : Predicate Clock Var)
    (h : ¬ catalogue.RuleClosedFor F p) : 0 < p.complexity := by
  classical
  have hex : ∃ B, catalogue.Branch p F.current.resets B := by
    by_contra hn
    exact h (Or.inl hn)
  exact branch_source_pos hex.choose_spec

theorem zero_complexity_ruleClosed [DecidableEq Clock]
    (F : TransitionForm Clock Var) (p : Predicate Clock Var) (hp : p.complexity = 0) :
    catalogue.RuleClosedFor F p := by
  classical
  by_contra hn
  have h := unclosed_source_pos F p hn
  omega
end ConcreteMixed
end STLTableau.Section3
