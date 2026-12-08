/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Closure.Residual.Closure

namespace STLTableau
open scoped STL
variable {Clock Var : Type*}

/-- Extending the outer reset preserves the next state's incoming valuation
on its free clocks after the same amount of time elapses. -/
protected theorem SyntacticallySubsumed.next_incoming_agree
    {Y : Set Clock} {Φ Ψ : TransitionForm Clock Var}
    (h : Φ ⊑[Y] Ψ) {N : StateForm Clock Var} (hn : Φ.nextPart = some N)
    (α : ClockValuation Clock) (δ : NNReal) :
    Set.EqOn (ClockResetSet.elapse (Ψ.current.resets.apply α) δ)
      (ClockResetSet.elapse (Φ.current.resets.apply α) δ) N.freeClocks := by
  intro c hc
  apply congrArg (fun x => x + δ)
  apply ClockResetSet.apply_eq_of_subset_of_not_extra h.currentResets α
  intro hextra
  exact Set.disjoint_left.1 h.outerFresh hextra
    ⟨Or.inr (by simpa only [hn] using hc), hextra.2⟩

namespace ExpansionRules

/-- Every predicate contributed by an rule branch in transition form has `Property`. -/
def BranchesPreserve
    (E : ExpansionRules Clock Var) (p : IntervalPredicate Clock Var)
    (Φ : TransitionForm Clock Var)
    (Property : IntervalPredicate Clock Var → Prop) : Prop :=
  ∀ {R Ψ B}, E.rule p R → Ψ ∈ R.branches →
    E.branchTransitionForm Φ.current.resets Ψ B → (B ⊑ Φ) →
      ∀ q, Judgement.predicate q ∈ B.current.locals → Property q

/-- Structural form of Proposition 4.16: any predicate property
preserved by rule branches is preserved by a `p`-expansion. -/
theorem PExpansion.preservesAllCurrentPredicates
    {E : ExpansionRules Clock Var} {p : IntervalPredicate Clock Var}
    {Φ Φ' : TransitionForm Clock Var}
    {Property : IntervalPredicate Clock Var → Prop}
    (hexp : E.PExpansion p Φ Φ')
    (hΦ : AllCurrentPredicates Φ Property)
    (hbranches : E.BranchesPreserve p Φ' Property) :
    AllCurrentPredicates Φ' Property := by
  intro q hq'
  by_cases hq : Judgement.predicate q ∈ Φ.current.locals
  · exact hΦ q hq
  · rcases hexp.2 with ⟨_, rfl⟩ | hnontrivial
    · exact (hq hq').elim
    · rcases hnontrivial.2.2.1.2 with
        hnorule | ⟨R, hR, Ψ, hΨ, B, hB, hBsub⟩
      · exact (hnontrivial.1 ⟨hexp.1, Or.inl hnorule⟩).elim
      · apply hbranches hR hΨ hB hBsub q
        exact hexp.newPredicate_mem_witnessBranch hnontrivial.1 hq' hq
          hR hΨ hB hBsub

/-- The optional rank contribution of one local judgement. Only unclosed
interval predicates contribute, exactly as in the multiset rank on open predicates. -/
noncomputable def rankEntry (E : ExpansionRules Clock Var)
    (Φ : TransitionForm Clock Var) (J : Judgement Clock Var) : Option ℕ := by
  classical
  cases J with
  | predicate p =>
      exact if E.RuleClosedFor Φ p then none else some p.complexity
  | terminal | clock | leftMarker | next | reset | conj => exact none

/-- The rank is the finite multiset of complexities of the
currently unclosed interval predicates. -/
noncomputable def rank (E : ExpansionRules Clock Var)
    (Φ : TransitionForm Clock Var) : Multiset ℕ :=
  Multiset.filterMap (rankEntry E Φ) Φ.current.locals_finite.toFinset.1

/-- Local judgement occurrences contributing the value `n` to the rank. -/
noncomputable def rankSupport (E : ExpansionRules Clock Var)
    (Φ : TransitionForm Clock Var) (n : ℕ) : Finset (Judgement Clock Var) := by
  classical
  exact Φ.current.locals_finite.toFinset.filter
    (fun J => rankEntry E Φ J = some n)

private theorem count_filterMap_eq_countP [DecidableEq β]
    (f : α → Option β) (s : Multiset α) (b : β) :
    (Multiset.filterMap f s).count b = s.countP (fun a => f a = some b) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      cases hfa : f a with
      | none => simp [Multiset.filterMap_cons_none a s hfa, hfa, ih]
      | some c =>
          by_cases hcb : c = b
          · subst c
            simp [Multiset.filterMap_cons_some f a s hfa, hfa, ih]
          · have hbc : b ≠ c := Ne.symm hcb
            simp [Multiset.filterMap_cons_some f a s hfa, hfa, ih, hcb, hbc]

/-- Number of occurrences of one complexity in the rank, expressed as the
cardinality of the corresponding finite set of local judgements. -/
theorem count_rank (E : ExpansionRules Clock Var)
    (Φ : TransitionForm Clock Var) (n : ℕ) :
    (E.rank Φ).count n = (E.rankSupport Φ n).card := by
  classical
  rw [rank, count_filterMap_eq_countP, Multiset.countP_eq_card_filter,
    rankSupport]
  rfl

theorem PExpansion.rankSupport_subset
    {E : ExpansionRules Clock Var} {p : IntervalPredicate Clock Var}
    {Φ Φ' : TransitionForm Clock Var}
    (hexp : E.PExpansion p Φ Φ') (hopen : ¬ E.RuleClosedFor Φ p)
    {n : ℕ} (hn : p.complexity ≤ n) :
    E.rankSupport Φ' n ⊆ E.rankSupport Φ n := by
  classical
  intro J hJ
  simp only [rankSupport, Finset.mem_filter] at hJ ⊢
  rcases hJ with ⟨hJ', hentry'⟩
  have hJset' : J ∈ Φ'.current.locals :=
    Φ'.current.locals_finite.mem_toFinset.mp hJ'
  cases J with
  | predicate q =>
      have hqopen' : ¬ E.RuleClosedFor Φ' q := by
        intro hclosed
        simp [rankEntry, hclosed] at hentry'
      have hqcomp : q.complexity = n := by
        simp only [rankEntry] at hentry'
        split at hentry'
        · contradiction
        · exact Option.some.inj hentry'
      have hq : Judgement.predicate q ∈ Φ.current.locals := by
        by_contra hq
        have hlt := hexp.localExpansionShape hopen hJset' hq
        omega
      refine ⟨Φ.current.locals_finite.mem_toFinset.mpr hq, ?_⟩
      have hqopen : ¬ E.RuleClosedFor Φ q := by
        intro hclosed
        exact hqopen' (hclosed.mono hexp.extension)
      simp [rankEntry, hqopen, hqcomp]
  | terminal | clock | leftMarker | next | reset | conj =>
      simp [rankEntry] at hentry'

/-- At and above the expanded complexity, no new multiplicity can appear in
the rank. This is the count-sensitive strengthening needed because distinct
predicates may have equal complexity. -/
theorem PExpansion.count_rank_le_of_complexity_le
    {E : ExpansionRules Clock Var} {p : IntervalPredicate Clock Var}
    {Φ Φ' : TransitionForm Clock Var}
    (hopen : ¬ E.RuleClosedFor Φ p) (hexp : E.PExpansion p Φ Φ')
    {n : ℕ} (hn : p.complexity ≤ n) :
    (E.rank Φ').count n ≤ (E.rank Φ).count n := by
  classical
  rw [count_rank, count_rank]
  exact Finset.card_le_card (hexp.rankSupport_subset hopen hn)

/-- The occurrence of the expanded predicate makes the count inequality
strict at its own complexity. -/
theorem PExpansion.count_rank_lt_at_complexity
    {E : ExpansionRules Clock Var} {p : IntervalPredicate Clock Var}
    {Φ Φ' : TransitionForm Clock Var}
    (hopen : ¬ E.RuleClosedFor Φ p) (hexp : E.PExpansion p Φ Φ') :
    (E.rank Φ').count p.complexity < (E.rank Φ).count p.complexity := by
  classical
  rw [count_rank, count_rank]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨hexp.rankSupport_subset hopen (le_refl _), ?_⟩
  intro heq
  have hpSource : Judgement.predicate p ∈ E.rankSupport Φ p.complexity := by
    simp [rankSupport, Φ.current.locals_finite.mem_toFinset, rankEntry,
      hexp.1, hopen]
  have hpTarget : Judgement.predicate p ∉ E.rankSupport Φ' p.complexity := by
    simp [rankSupport, rankEntry, hexp.target_ruleClosed]
  apply hpTarget
  rw [heq]
  exact hpSource

/-- The strict multiset order `≺ᵐ` on predicate ranks. -/
def RankLT (M N : Multiset ℕ) : Prop :=
  Multiset.IsDershowitzMannaLT M N

theorem rankLT_wellFounded : WellFounded RankLT :=
  Multiset.wellFounded_isDershowitzMannaLT

/-- The exact decomposition principle used in the final combinatorial step
of the multiset rank-decrease argument: `Z` contains removed obligations and is nonempty,
while every newly introduced obligation in `Y` is smaller than one of them. -/
theorem rankLT_of_decomposition {M N : Multiset ℕ}
    (h : ∃ X Y Z,
      Z ≠ 0 ∧ M = X + Y ∧ N = X + Z ∧
        ∀ y ∈ Y, ∃ z ∈ Z, y < z) :
    RankLT M N :=
  h

/-- A nontrivial expansion replaces the
occurrence belonging to `p` by finitely many strictly smaller occurrences,
possibly removing further occurrences as predicates become rule-closed. -/
theorem PExpansion.rankDecrease
    {E : ExpansionRules Clock Var} {p : IntervalPredicate Clock Var}
    {Φ Φ' : TransitionForm Clock Var}
    (hopen : ¬ E.RuleClosedFor Φ p) (hexp : E.PExpansion p Φ Φ') :
    RankLT (E.rank Φ') (E.rank Φ) := by
  classical
  let M := E.rank Φ'
  let N := E.rank Φ
  have hpZ : p.complexity ∈ N - M := by
    rw [← Multiset.count_pos, Multiset.count_sub, Nat.sub_pos_iff_lt]
    exact hexp.count_rank_lt_at_complexity hopen
  apply rankLT_of_decomposition
  refine ⟨M ∩ N, M - N, N - M, ?_, ?_, ?_, ?_⟩
  · intro hzero
    rw [hzero] at hpZ
    simp at hpZ
  · simpa [add_comm] using (Multiset.sub_add_inter M N).symm
  · simpa [add_comm, Multiset.inter_comm] using
      (Multiset.sub_add_inter N M).symm
  · intro y hy
    refine ⟨p.complexity, hpZ, ?_⟩
    by_contra hlt
    have hle : p.complexity ≤ y := Nat.le_of_not_gt hlt
    have hcount := hexp.count_rank_le_of_complexity_le hopen hle
    have hypos : 0 < (M - N).count y := Multiset.count_pos.mpr hy
    rw [Multiset.count_sub, Nat.sub_pos_iff_lt] at hypos
    exact (Nat.not_lt_of_ge hcount hypos)

/-- Every proper intermediate extension below a closure still has an
unclosed current interval predicate. This is the first step of
the finite expansion sequence argument. -/
theorem IsClosure.exists_not_ruleClosed_of_between_ne
    {E : ExpansionRules Clock Var} {Φ Φc Θ : TransitionForm Clock Var}
    (hclosure : E.IsClosure Φ Φc) (hΦΘ : Φ ⊑ Θ) (hΘc : Θ ⊑ Φc)
    (hne : Θ ≠ Φc) :
    ∃ p, Judgement.predicate p ∈ Θ.current.locals ∧
      ¬ E.RuleClosedFor Θ p := by
  classical
  have hnclosed : ¬ E.IsClosed Θ := by
    intro hclosed
    have hcΘ : Φc ⊑ Θ := hclosure.minimal Θ hΦΘ hclosed hΘc
    exact hne (hΘc.antisymm hcΘ)
  rw [IsClosed] at hnclosed
  obtain ⟨p, hp⟩ := not_forall.mp hnclosed
  exact ⟨p, Classical.not_imp.mp hp⟩

/-- A minimal rule-closed member of the finite interval between `Θ` and a
fixed upper transition form. -/
structure MinimalRuleClosedBetween (E : ExpansionRules Clock Var)
    (Θ Φc : TransitionForm Clock Var) (p : IntervalPredicate Clock Var) where
  form : TransitionForm Clock Var
  extension : Θ ⊑ form
  ruleClosed : E.RuleClosedFor form p
  upper : form ⊑ Φc
  minimal : ∀ Ξ : TransitionForm Clock Var,
    (Θ ⊑ Ξ) → E.RuleClosedFor Ξ p → (Ξ ⊑ Φc) →
      (Ξ ⊑ form) → (form ⊑ Ξ)

theorem MinimalRuleClosedBetween.pExpansion
    {E : ExpansionRules Clock Var} {Θ Φc : TransitionForm Clock Var}
    {p : IntervalPredicate Clock Var}
    (hmin : E.MinimalRuleClosedBetween Θ Φc p)
    (hp : Judgement.predicate p ∈ Θ.current.locals)
    (hopen : ¬ E.RuleClosedFor Θ p) :
    E.PExpansion p Θ hmin.form := by
  refine ⟨hp, Or.inr ⟨hopen, hmin.extension, hmin.ruleClosed, ?_⟩⟩
  intro Ξ hΘΞ hclosed hΞform
  exact hmin.minimal Ξ hΘΞ hclosed (hΞform.trans hmin.upper) hΞform

/-- A finite sequence of nontrivial single-predicate expansions. The
inductive presentation is equivalent to the list in
the finite expansion sequence argument, while making finiteness structural. -/
inductive ExpansionPath (E : ExpansionRules Clock Var) :
    TransitionForm Clock Var → TransitionForm Clock Var → Prop
  | refl (Φ) : ExpansionPath E Φ Φ
  | step {p : IntervalPredicate Clock Var} {Φ₀ Φ₁ Φ₂}
      (openAtSource : ¬ E.RuleClosedFor Φ₀ p)
      (expansion : E.PExpansion p Φ₀ Φ₁)
      (tail : ExpansionPath E Φ₁ Φ₂) :
      ExpansionPath E Φ₀ Φ₂

/-- Any property preserved by one nontrivial expansion is preserved along a
finite expansion path. This is the induction used by
Corollary C.16. -/
theorem ExpansionPath.preserve
    {E : ExpansionRules Clock Var} {Property : TransitionForm Clock Var → Prop}
    (hstep : ∀ {p : IntervalPredicate Clock Var} {Φ Φ'},
      (¬ E.RuleClosedFor Φ p) → E.PExpansion p Φ Φ' →
        Property Φ → Property Φ')
    {Φ₀ Φ₁ : TransitionForm Clock Var}
    (hpath : E.ExpansionPath Φ₀ Φ₁) (hΦ₀ : Property Φ₀) : Property Φ₁ := by
  induction hpath with
  | refl => exact hΦ₀
  | step hopen hexp _ ih => exact ih (hstep hopen hexp hΦ₀)

/-- One expansion step that remains below a chosen closure. -/
structure ClosureStep (E : ExpansionRules Clock Var)
    (Φc Θ : TransitionForm Clock Var) where
  predicate : IntervalPredicate Clock Var
  target : TransitionForm Clock Var
  openAtSource : ¬ E.RuleClosedFor Θ predicate
  expansion : E.PExpansion predicate Θ target
  upper : target ⊑ Φc

/-- The sole choice principle needed by the sequence construction: every
proper intermediate form admits a nontrivial expansion still below the
closure. -/
def StepsAvailableBelow (E : ExpansionRules Clock Var)
    (Φ Φc : TransitionForm Clock Var) : Prop :=
  ∀ Θ, (Φ ⊑ Θ) → (Θ ⊑ Φc) → Θ ≠ Φc →
    Nonempty (E.ClosureStep Φc Θ)

/-- Existence of the minimal element selected from the finite family
of rule-closed forms between an intermediate form and the closure. -/
def MinimalRuleClosedAvailableBelow (E : ExpansionRules Clock Var)
    (Φc : TransitionForm Clock Var) : Prop :=
  ∀ (Θ : TransitionForm Clock Var) (p : IntervalPredicate Clock Var),
    (Θ ⊑ Φc) → Judgement.predicate p ∈ Θ.current.locals →
      (¬ E.RuleClosedFor Θ p) → Nonempty (E.MinimalRuleClosedBetween Θ Φc p)

/-- Finiteness gives a rule-closed form below `Φc` of minimum component count.
Under subsumption, equal component counts imply equality of the forms.
The chosen form is therefore minimal under subsumption. -/
theorem IsClosed.minimalRuleClosedAvailableBelow
    {E : ExpansionRules Clock Var} {Φc : TransitionForm Clock Var}
    (hclosedc : E.IsClosed Φc) : E.MinimalRuleClosedAvailableBelow Φc := by
  intro Θ p hΘc hp hopen
  let Candidate : TransitionForm Clock Var → Prop := fun Ξ =>
    (Θ ⊑ Ξ) ∧ E.RuleClosedFor Ξ p ∧ (Ξ ⊑ Φc)
  have hpΦc : Judgement.predicate p ∈ Φc.current.locals := hΘc.currentLocals hp
  have hnonempty : ∃ Ξ, Candidate Ξ := by
    refine ⟨Φc, hΘc, hclosedc p hpΦc, ?_⟩
    exact syntacticallySubsumed_refl (∅ : Set Clock) Φc
      (by intro c hc; exact hc.elim)
  obtain ⟨Φmin, hmin⟩ :=
    exists_minimalFor_of_wellFoundedLT Candidate
      TransitionForm.componentCount hnonempty
  refine ⟨
    { form := Φmin
      extension := hmin.1.1
      ruleClosed := hmin.1.2.1
      upper := hmin.1.2.2
      minimal := ?_ }⟩
  intro Ξ hΘΞ hclosedΞ hΞc hΞmin
  have hΞCount : Ξ.componentCount ≤ Φmin.componentCount :=
    hΞmin.componentCount_le
  have hminCount : Φmin.componentCount ≤ Ξ.componentCount :=
    hmin.2 ⟨hΘΞ, hclosedΞ, hΞc⟩ hΞCount
  have heq : Ξ = Φmin :=
    hΞmin.eq_of_componentCount_eq (Nat.le_antisymm hΞCount hminCount)
  subst Ξ
  exact hΞmin

theorem IsClosure.stepsAvailable_of_minimalRuleClosedAvailable
    {E : ExpansionRules Clock Var} {Φ Φc : TransitionForm Clock Var}
    (hclosure : E.IsClosure Φ Φc)
    (hminimal : E.MinimalRuleClosedAvailableBelow Φc) :
    E.StepsAvailableBelow Φ Φc := by
  intro Θ hΦΘ hΘc hne
  obtain ⟨p, hp, hopen⟩ :=
    hclosure.exists_not_ruleClosed_of_between_ne hΦΘ hΘc hne
  obtain ⟨hmin⟩ := hminimal Θ p hΘc hp hopen
  exact ⟨
    { predicate := p
      target := hmin.form
      openAtSource := hopen
      expansion := hmin.pExpansion hp hopen
      upper := hmin.upper }⟩

/-- The well-founded-recursion part of
the finite expansion sequence argument. Once the finite interval supplies a next
minimal expansion, strict rank decrease forces the path to be finite. -/
theorem IsClosure.expansionPath_of_stepsAvailable
    {E : ExpansionRules Clock Var} {Φ Φc : TransitionForm Clock Var}
    (hclosure : E.IsClosure Φ Φc) (hsteps : E.StepsAvailableBelow Φ Φc) :
    E.ExpansionPath Φ Φc := by
  let R : TransitionForm Clock Var → TransitionForm Clock Var → Prop :=
    fun Θ₁ Θ₀ => RankLT (E.rank Θ₁) (E.rank Θ₀)
  have hR : WellFounded R := rankLT_wellFounded.onFun
  have aux : ∀ Θ, (Φ ⊑ Θ) → (Θ ⊑ Φc) → E.ExpansionPath Θ Φc := by
    intro Θ
    induction Θ using hR.induction with
    | h Θ ih =>
        intro hΦΘ hΘc
        by_cases heq : Θ = Φc
        · subst Θ
          exact ExpansionPath.refl Φc
        · obtain ⟨s⟩ := hsteps Θ hΦΘ hΘc heq
          apply ExpansionPath.step s.openAtSource s.expansion
          apply ih s.target
          · exact s.expansion.rankDecrease s.openAtSource
          · exact hΦΘ.trans s.expansion.extension
          · exact s.upper
  exact aux Φ
    (syntacticallySubsumed_refl (∅ : Set Clock) Φ (by intro c hc; exact hc.elim))
    hclosure.extension

/-- The finite expansion sequence argument uses minimal elements of
the componentwise interval below the closure. -/
theorem IsClosure.expansionPath_of_minimalRuleClosedAvailable
    {E : ExpansionRules Clock Var} {Φ Φc : TransitionForm Clock Var}
    (hclosure : E.IsClosure Φ Φc)
    (hminimal : E.MinimalRuleClosedAvailableBelow Φc) :
    E.ExpansionPath Φ Φc :=
  hclosure.expansionPath_of_stepsAvailable
    (hclosure.stepsAvailable_of_minimalRuleClosedAvailable hminimal)

/-- Every closure admits a finite expansion sequence. -/
theorem IsClosure.expansionPath
    {E : ExpansionRules Clock Var} {Φ Φc : TransitionForm Clock Var}
    (hclosure : E.IsClosure Φ Φc) : E.ExpansionPath Φ Φc :=
  hclosure.expansionPath_of_minimalRuleClosedAvailable
    hclosure.closed.minimalRuleClosedAvailableBelow

end ExpansionRules

end STLTableau
