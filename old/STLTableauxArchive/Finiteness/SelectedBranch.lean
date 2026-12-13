import STLTableaux.Finiteness.Derivation.Branches.RawBranchCompleteness
import STLTableaux.Finiteness.Derivation.Branches.RawBranchNormalization
import STLTableaux.Closure.Normalization.NormalizedStability

/-! Actual fresh branch selection followed by safe normalization. This is one
local expansion, not existence of a whole resolution tree or bounded path. -/
namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

/-- Infinite-clock corollary of the chosen-name finite-family theorem. -/
theorem finite_fresh_rule [DecidableEq Clock] [Infinite Clock]
    {p : IntervalPredicate Clock Var} {R : ExpansionRule Clock Var}
    (hr : STLTableau.ConcreteRule p R) (Γ : MixedJ Clock Var) :
    ∃ R', STLTableau.ConcreteRule p R' ∧ ∀ B ∈ R'.branches,
      FreshFor (Predicate.ofFinite p) (Judgement.ofFinite B) Γ := by
  obtain ⟨x,hx⟩ := ((syntaxClocks_finite Γ).union
    (syntaxClocks_finite (.predicate (Predicate.ofFinite p)))).exists_notMem
  obtain ⟨R',hr',hf⟩ := finite_fresh_rule_at hr Γ x hx
  exact ⟨R',hr',fun B hm => (hf B hm).1⟩

/-- Infinite-clock corollary of the chosen-name infinite-timing family theorem. -/
theorem infinite_fresh_rule [DecidableEq Clock] [Infinite Clock]
    {p : UnboundedClocked.Predicate Clock Var} {Bs : List (UnboundedClocked.Node Clock Var)}
    (hr : UnboundedClocked.ConcreteRule p Bs) (Γ : MixedJ Clock Var) :
    ∃ Bs', UnboundedClocked.ConcreteRule p Bs' ∧ ∀ B ∈ Bs',
      FreshFor (Predicate.ofUnbounded p) (Judgement.ofUnbounded B) Γ := by
  obtain ⟨x,hx⟩ := ((syntaxClocks_finite Γ).union
    (syntaxClocks_finite (.predicate (Predicate.ofUnbounded p)))).exists_notMem
  obtain ⟨Bs',hr',hf⟩ := infinite_fresh_rule_at hr Γ x hx
  exact ⟨Bs',hr',fun B hm => (hf B hm).1⟩

/-- Choose fresh RULE parameters before selecting a branch. The result is
an actual raw branch, fresh against all context names (including future guards
and reset bindings), satisfied on the same signal/partition, with the FULL
scoped invariant. Neither branch choice nor freshness is assumed. -/
theorem RawBranch.exists_preserving_fresh [DecidableEq Clock] [Infinite Clock]
    (p : Predicate Clock Var) (hp : p.Ready) (hn : ¬ p.IsAtomic) (Γ : MixedJ Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hi : ∀ hk : k.1 < P.size, p.Invariant σ P α k hk)
    (hst : σ.StablePartition p.formula P)
    (hs : Judgement.holds σ P α k (.predicate p)) :
    ∃ B, RawBranch p B ∧ FreshFor p B Γ ∧ Judgement.holds σ P α k B ∧
      B.EvaluatedInvariant σ P α k ∧ B.UnderlyingStable σ P := by
  obtain ⟨B,hB⟩ := RawBranch.exists_of_ready p hp hn
  cases hB with
  | @finite p₀ R rule B₀ _ =>
      obtain ⟨R',hr,hfresh⟩ := finite_fresh_rule rule Γ
      have hi₀ : ∀ hk : k.1 < P.size, STLTableau.Invariant σ P α k hk p₀ := by
        intro hk
        cases p₀ <;> exact hi hk
      have hst₀ : σ.StablePartition p₀.formula P := by simpa using hst
      obtain ⟨C,hm,hC,hI⟩ := STLTableau.rule_complete_preserving hr σ P α k hi₀ hst₀
        ((Judgement.holds_ofFinite σ P α k (.predicate p₀)).1 hs)
      exact ⟨_,.finite hr hm,hfresh C hm,(Judgement.holds_ofFinite σ P α k C).2 hC,
        (Judgement.evaluatedInvariant_ofFinite σ P α k C).2 hI,
        GeneratorStability.finite_branch_stable hr hm σ P hst₀⟩
  | @infinite p₀ Bs rule B₀ _ =>
      obtain ⟨Bs',hr,hfresh⟩ := infinite_fresh_rule rule Γ
      have hi₀ : ∀ hk : k.1 < P.size, UnboundedClocked.Invariant σ P α k hk p₀ := by
        intro hk
        cases p₀ <;> exact hi hk
      have hst₀ : σ.StablePartition p₀.formula P := by simpa using hst
      obtain ⟨C,hm,hC,hI⟩ := UnboundedClocked.rule_complete_preserving hr σ P α k hi₀ hst₀
        ((Judgement.holds_ofUnbounded σ P α k (.predicate p₀)).1 hs)
      exact ⟨_,.infinite hr hm,hfresh C hm,(Judgement.holds_ofUnbounded σ P α k C).2 hC,
        (Judgement.evaluatedInvariant_ofUnbounded σ P α k C).2 hI,
        GeneratorStability.infinite_branch_stable hr hm σ P hst₀⟩
  | opening c m kind a φ =>
      obtain ⟨x,hx⟩ := (syntaxClocks_finite Γ).exists_notMem
      obtain ⟨m',hm⟩ := (UnboundedClocked.opening_correct σ P α k x kind a φ).1
        ((Judgement.holds_ofUnbounded σ P α k (.plain _)).1 hs)
      have hfresh : FreshFor (.plain (UnboundedClocked.formula kind a φ))
          (Judgement.ofUnbounded (UnboundedClocked.opening x m' kind a φ)) Γ := by
        simpa [FreshFor,resetNames,syntaxClocks,Judgement.ofUnbounded,
          UnboundedClocked.opening,Set.disjoint_left] using hx
      exact ⟨_,.opening x m' kind a φ,hfresh,(Judgement.holds_ofUnbounded σ P α k _).2 hm,
        (Judgement.evaluatedInvariant_ofUnbounded σ P α k _).2
          (UnboundedClocked.opening_preserves σ P α k x m' kind a φ hm),
        GeneratorStability.opening_branch_stable x m' kind a φ σ P hst⟩

variable [DecidableEq Clock] [Infinite Clock]

/-- A ready satisfied non-atomic predicate admits a concrete fresh branch whose
constructed safe normal form preserves truth, the FULL invariant and stability.
No branch-choice or normalization-existence premise is supplied. -/
theorem exists_selected_branch
    (p : Predicate Clock Var) (hp : p.Ready) (hn : ¬ p.IsAtomic) (Γ : MixedJ Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hi : ∀ hk : k.val < P.size, p.Invariant σ P α k hk)
    (hst : σ.StablePartition p.formula P)
    (hs : Section3.Judgement.holds σ P α k (.predicate p)) :
    ∃ (B : MixedJ Clock Var) (F : Section3.TransitionForm Clock Var),
      RawBranch p B ∧ FreshFor p B Γ ∧ SafeNormalization B F ∧ F.current.guards = ∅ ∧
      F.holds σ P α k ∧ F.EvaluatedInvariant σ P α k ∧ F.UnderlyingStable σ P := by
  obtain ⟨B,hB,hfresh,htrue,hfull,hstable⟩ :=
    RawBranch.exists_preserving_fresh p hp hn Γ σ P α k hi hst hs
  obtain ⟨F,hsafe,hguards⟩ := hB.safe_normalization
  exact ⟨B,F,hB,hfresh,hsafe,hguards,(hsafe.holds σ P α k).2 htrue,
    (hB.invariant_normalization hsafe.normalizes σ P α k).2 hfull,
    (Section3.TransitionForm.normalize_underlyingStable B hsafe.normalizes σ P).2 hstable⟩

end STLTableau.Section4.Finiteness
