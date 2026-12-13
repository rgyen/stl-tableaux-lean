import STLTableaux.Finiteness.Derivation.Branches.RawBranchCompleteness

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

/-- From an actual syntactic rule family, select one branch satisfying both
its real judgement and every scoped full invariant. The supplied arbitrary
branch is not assumed satisfied and may be replaced. -/
theorem RawBranch.select_preserving [DecidableEq Clock]
    {p : Predicate Clock Var} {B : MixedJ Clock Var} (h : RawBranch p B)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hi : ∀ hk : k.1 < P.size, p.Invariant σ P α k hk)
    (hst : σ.StablePartition p.formula P)
    (hs : Judgement.holds σ P α k (.predicate p)) :
    ∃ C, RawBranch p C ∧ Judgement.holds σ P α k C ∧
      C.EvaluatedInvariant σ P α k ∧ C.UnderlyingStable σ P := by
  cases h with
  | @finite p₀ R rule B₀ _ =>
      have hi₀ : ∀ hk : k.1 < P.size, STLTableau.Invariant σ P α k hk p₀ := by
        intro hk
        cases p₀ <;> exact hi hk
      have hst₀ : σ.StablePartition p₀.formula P := by simpa using hst
      obtain ⟨C,hm,hC,hI⟩ := STLTableau.rule_complete_preserving rule σ P α k hi₀ hst₀
        ((Judgement.holds_ofFinite σ P α k (.predicate p₀)).1 hs)
      exact ⟨_,.finite rule hm,(Judgement.holds_ofFinite σ P α k C).2 hC,
        (Judgement.evaluatedInvariant_ofFinite σ P α k C).2 hI,
        GeneratorStability.finite_branch_stable rule hm σ P hst₀⟩
  | @infinite p₀ Bs rule B₀ _ =>
      have hi₀ : ∀ hk : k.1 < P.size, UnboundedClocked.Invariant σ P α k hk p₀ := by
        intro hk
        cases p₀ <;> exact hi hk
      have hst₀ : σ.StablePartition p₀.formula P := by simpa using hst
      obtain ⟨C,hm,hC,hI⟩ := UnboundedClocked.rule_complete_preserving rule σ P α k hi₀ hst₀
        ((Judgement.holds_ofUnbounded σ P α k (.predicate p₀)).1 hs)
      exact ⟨_,.infinite rule hm,(Judgement.holds_ofUnbounded σ P α k C).2 hC,
        (Judgement.evaluatedInvariant_ofUnbounded σ P α k C).2 hI,
        GeneratorStability.infinite_branch_stable rule hm σ P hst₀⟩
  | opening c m kind a φ =>
      obtain ⟨m',hm⟩ := (UnboundedClocked.opening_correct σ P α k c kind a φ).1
        ((Judgement.holds_ofUnbounded σ P α k (.plain _)).1 hs)
      exact ⟨_,.opening c m' kind a φ,(Judgement.holds_ofUnbounded σ P α k _).2 hm,
        (Judgement.evaluatedInvariant_ofUnbounded σ P α k _).2
          (UnboundedClocked.opening_preserves σ P α k c m' kind a φ hm),
        GeneratorStability.opening_branch_stable c m' kind a φ σ P hst⟩

/-- For a satisfied non-atomic input predicate with its invariant on a fully
stable partition, an expansion branch preserves satisfaction, the predicate
invariants, and stability of the underlying formulas. -/
theorem RawBranch.exists_preserving [DecidableEq Clock] [Nontrivial Clock]
    (p : Predicate Clock Var) (hp : p.Ready) (hn : ¬ p.IsAtomic)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hi : ∀ hk : k.1 < P.size, p.Invariant σ P α k hk)
    (hst : σ.StablePartition p.formula P)
    (hs : Judgement.holds σ P α k (.predicate p)) :
    ∃ B, RawBranch p B ∧ Judgement.holds σ P α k B ∧
      B.EvaluatedInvariant σ P α k ∧ B.UnderlyingStable σ P := by
  obtain ⟨B,hB⟩ := RawBranch.exists_of_ready p hp hn
  exact hB.select_preserving σ P α k hi hst hs

end STLTableau.Section4.Finiteness
