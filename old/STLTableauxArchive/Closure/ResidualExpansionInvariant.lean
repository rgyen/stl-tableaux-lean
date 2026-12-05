/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Semantics.ResidualPredicateClocks
import STLTableauxArchive.Closure.ResidualSubsumptionSemantics
import STLTableauxArchive.Closure.Residual.Closure
import STLTableauxArchive.Rules.Invariants.ReplacementConsequences

/-! Invariant transport through expansions and closures with residual branch representatives. -/
namespace STLTableau
open scoped STL
variable {Clock Var : Type*}

theorem StateForm.nonPredicateSatisfies_of_extension
    {S₁ S₂ : StateForm Clock Var}
    (hC : S₁.constraints ⊆ S₂.constraints)
    (hΛ : S₁.resets.Subset S₂.resets)
    (hL : S₁.locals ⊆ S₂.locals)
    (hfresh : Disjoint (S₂.resets.clocks \ S₁.resets.clocks)
      (⋃ Ψ ∈ S₁.locals, Ψ.freeClocks \ S₁.resets.clocks))
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : Judgement.Position P}
    (h₂ : S₂.NonPredicateSatisfies σ P α k) : S₁.NonPredicateSatisfies σ P α k := by
  refine ⟨fun g hg => h₂.1 g (hC hg), ?_⟩
  intro Ψ hΨ
  have hsat₂ := h₂.2 Ψ (hL hΨ)
  apply (Judgement.nonPredicateSatisfies_congr_of_agree (σ := σ) (P := P) (k := k) ?_).1 hsat₂
  intro c hc
  apply ClockResetSet.apply_eq_of_subset_of_not_extra hΛ α
  intro hextra
  exact Set.disjoint_left.1 hfresh hextra
    (Set.mem_iUnion.2 ⟨Ψ, Set.mem_iUnion.2 ⟨hΨ, ⟨hc, hextra.2⟩⟩⟩)

theorem transitionForm_nonPredicate_subsumption_sound {Y : Set Clock}
    {Φ₁ Φ₂ : TransitionForm Clock Var} (hsub : Φ₁ ⊑[Y] Φ₂)
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : Judgement.Position P}
    (h₂ : Φ₂.NonPredicateSatisfies σ P α k) : Φ₁.NonPredicateSatisfies σ P α k := by
  have hcurrentFresh : Disjoint
      (Φ₂.current.resets.clocks \ Φ₁.current.resets.clocks)
      (⋃ Ψ ∈ Φ₁.current.locals,
        Ψ.freeClocks \ Φ₁.current.resets.clocks) := by
    apply hsub.outerFresh.mono_right
    rintro c hc
    obtain ⟨Ψ, hΨ, hc, hcr⟩ := Set.mem_iUnion₂.1 hc
    exact ⟨Or.inl (Set.mem_iUnion₂.2 ⟨Ψ, hΨ, hc⟩), hcr⟩
  have hstate₁ : Φ₁.current.NonPredicateSatisfies σ P α k :=
    StateForm.nonPredicateSatisfies_of_extension hsub.currentConstraints hsub.currentResets
      hsub.currentLocals hcurrentFresh ⟨h₂.1, h₂.2.1⟩
  refine ⟨hstate₁.1, hstate₁.2, ?_⟩
  cases h₁ : Φ₁.nextPart with
  | none => simp
  | some N₁ =>
      have hsome₂ : Φ₂.nextPart.isSome = true := by
        exact hsub.nextShape (by simp [h₁])
      obtain ⟨N₂, h₂next⟩ := Option.isSome_iff_exists.mp hsome₂
      simp only [TransitionForm.NonPredicateSatisfies, h₂next] at h₂
      simp only
      by_cases hk : k.1 < P.size
      · simp only [dif_pos hk] at h₂ ⊢
        let δ := Judgement.duration P ⟨k.1, hk⟩
        let β₁ := ClockResetSet.elapse (Φ₁.current.resets.apply α) δ
        let β₂ := ClockResetSet.elapse (Φ₂.current.resets.apply α) δ
        have hN₂ : N₂.NonPredicateSatisfies σ P β₂ ⟨k.1 + 1, by omega⟩ := by
          simpa [β₂, δ] using h₂.2.2
        have hN₁₂ : N₁.NonPredicateSatisfies σ P β₂ ⟨k.1 + 1, by omega⟩ :=
          StateForm.nonPredicateSatisfies_of_extension
            (hsub.nextConstraints N₁ N₂ h₁ h₂next)
            (hsub.nextResets N₁ N₂ h₁ h₂next)
            (hsub.nextLocals N₁ N₂ h₁ h₂next)
            (hsub.nextFresh N₁ N₂ h₁ h₂next) hN₂
        have hagree : ∀ c ∈ N₁.freeClocks, β₂ c = β₁ c :=
          fun _ hc => hsub.next_incoming_agree h₁ α δ hc
        exact (StateForm.nonPredicateSatisfies_congr_of_agree N₁ hagree σ P
          ⟨k.1 + 1, by omega⟩).1 hN₁₂
      · simp only [dif_neg hk] at h₂
        exact False.elim h₂.2.2

/-- Existing current predicate invariants survive a syntactically fresh reset
extension. -/
theorem SyntacticallySubsumed.currentInvariant_of_source
    {Y : Set Clock} {Φ₁ Φ₂ : TransitionForm Clock Var}
    (hsub : Φ₁ ⊑[Y] Φ₂) (J : MarkedInterval) (α : ClockValuation Clock)
    (hinv : Judgement.SetInvariant J (Φ₁.current.resets.apply α)
      Φ₁.current.locals)
    {p : IntervalPredicate Clock Var}
    (hp : Judgement.predicate p ∈ Φ₁.current.locals) :
    IntervalPredicate.Invariant J (Φ₂.current.resets.apply α) p := by
  apply (IntervalPredicate.invariant_congr J
    (Φ₁.current.resets.apply α) (Φ₂.current.resets.apply α) p ?_).mp
    (hinv p hp)
  intro c hc
  symm
  apply ClockResetSet.apply_eq_of_subset_of_not_extra hsub.currentResets α
  intro hextra
  apply Set.disjoint_left.1 hsub.outerFresh hextra
  refine ⟨?_, hextra.2⟩
  apply Or.inl
  apply Set.mem_iUnion.2
  refine ⟨Judgement.predicate p, Set.mem_iUnion.2 ⟨hp, ?_⟩⟩
  change c ∈ Judgement.predicateClocks p
  simpa [Judgement.predicateClocks] using hc

/-- Existing next predicate invariants survive both the fresh outer-reset
extension and the fresh extension of the next component's reset set. -/
theorem SyntacticallySubsumed.nextInvariant_of_source
    {Y : Set Clock} {σ : FiniteSignal Var} {Φ₁ Φ₂ : TransitionForm Clock Var}
    (hsub : Φ₁ ⊑[Y] Φ₂) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P)
    (hnext : k.1 + 1 < P.size)
    {N₁ N₂ : StateForm Clock Var} (hN₁ : Φ₁.nextPart = some N₁)
    (hN₂ : Φ₂.nextPart = some N₂)
    (hinv : Judgement.SetInvariant (P.interval ⟨k.1 + 1, by omega⟩)
      (N₁.resets.apply (ClockResetSet.elapse (Φ₁.current.resets.apply α)
        (Judgement.duration P ⟨k.1, by omega⟩))) N₁.locals)
    {p : IntervalPredicate Clock Var}
    (hp : Judgement.predicate p ∈ N₁.locals) :
    IntervalPredicate.Invariant (P.interval ⟨k.1 + 1, by omega⟩)
      (N₂.resets.apply (ClockResetSet.elapse (Φ₂.current.resets.apply α)
        (Judgement.duration P ⟨k.1, by omega⟩))) p := by
  have hk : k.1 < P.size := by omega
  let β₁ := ClockResetSet.elapse (Φ₁.current.resets.apply α)
    (Judgement.duration P ⟨k.1, hk⟩)
  let β₂ := ClockResetSet.elapse (Φ₂.current.resets.apply α)
    (Judgement.duration P ⟨k.1, hk⟩)
  apply (IntervalPredicate.invariant_congr (P.interval ⟨k.1 + 1, by omega⟩)
    (N₁.resets.apply β₁) (N₂.resets.apply β₂) p ?_).mp
  · simpa [β₁] using hinv p hp
  · intro c hc
    calc
      N₁.resets.apply β₁ c = N₁.resets.apply β₂ c := by
        apply ClockResetSet.apply_eq_apply_of_agree_outside
        intro hcN₁
        symm
        apply hsub.next_incoming_agree hN₁ α (Judgement.duration P ⟨k.1, hk⟩)
        apply Or.inr
        apply Set.mem_iUnion.2
        refine ⟨Judgement.predicate p, Set.mem_iUnion.2 ⟨hp, ?_⟩⟩
        refine ⟨?_, hcN₁⟩
        change c ∈ Judgement.predicateClocks p
        simpa [Judgement.predicateClocks] using hc
      _ = N₂.resets.apply β₂ c := by
        symm
        apply ClockResetSet.apply_eq_of_subset_of_not_extra
          (hsub.nextResets N₁ N₂ hN₁ hN₂) β₂
        intro hextra
        apply Set.disjoint_left.1 (hsub.nextFresh N₁ N₂ hN₁ hN₂) hextra
        apply Set.mem_iUnion.2
        refine ⟨Judgement.predicate p, Set.mem_iUnion.2 ⟨hp, ?_⟩⟩
        refine ⟨?_, hextra.2⟩
        change c ∈ Judgement.predicateClocks p
        simpa [Judgement.predicateClocks] using hc

namespace TransitionForm

/-- Remove one judgement from the optional next component, leaving an absent
next component absent. -/
def eraseStateLocal (J : Judgement Clock Var) (S : StateForm Clock Var) :
    StateForm Clock Var :=
  { constraints := S.constraints
    constraints_finite := S.constraints_finite
    resets := S.resets
    locals := S.locals \ {J}
    locals_finite := S.locals_finite.sdiff
    locals_are_local := fun K hK => S.locals_are_local K hK.1 }

def eraseNextLocal (J : Judgement Clock Var)
    (Φ : TransitionForm Clock Var) : TransitionForm Clock Var :=
  { current := Φ.current
    nextPart := Φ.nextPart.map (eraseStateLocal J) }

theorem subsumed_eraseNextLocal
    (J : Judgement Clock Var) (Φ : TransitionForm Clock Var) :
    Φ.eraseNextLocal J ⊑ Φ := by
  refine ⟨by intro c hc; exact hc.elim, fun _ h => h,
    ClockResetSet.subset_refl _, fun _ h => h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hΦ : Φ.nextPart <;> simp [eraseNextLocal, hΦ]
  · intro N₁ N₂ h₁ h₂
    cases hΦ : Φ.nextPart with
    | none => simp [eraseNextLocal, hΦ] at h₁
    | some S =>
        have h₁' : eraseStateLocal J S = N₁ := by
          simpa [eraseNextLocal, hΦ] using h₁
        have h₂' : S = N₂ := Option.some.inj (hΦ.symm.trans h₂)
        subst N₁; subst N₂
        exact fun _ h => h
  · intro N₁ N₂ h₁ h₂
    cases hΦ : Φ.nextPart with
    | none => simp [eraseNextLocal, hΦ] at h₁
    | some S =>
        have h₁' : eraseStateLocal J S = N₁ := by
          simpa [eraseNextLocal, hΦ] using h₁
        have h₂' : S = N₂ := Option.some.inj (hΦ.symm.trans h₂)
        subst N₁; subst N₂
        exact ClockResetSet.subset_refl _
  · intro N₁ N₂ h₁ h₂
    cases hΦ : Φ.nextPart with
    | none => simp [eraseNextLocal, hΦ] at h₁
    | some S =>
        have h₁' : eraseStateLocal J S = N₁ := by
          simpa [eraseNextLocal, hΦ] using h₁
        have h₂' : S = N₂ := Option.some.inj (hΦ.symm.trans h₂)
        subst N₁; subst N₂
        exact fun _ h => h.1
  · simp [eraseNextLocal]
  · intro N₁ N₂ h₁ h₂
    cases hΦ : Φ.nextPart with
    | none => simp [eraseNextLocal, hΦ] at h₁
    | some S =>
        have h₁' : eraseStateLocal J S = N₁ := by
          simpa [eraseNextLocal, hΦ] using h₁
        have h₂' : S = N₂ := Option.some.inj (hΦ.symm.trans h₂)
        subst N₁; subst N₂
        simp [eraseStateLocal]

theorem source_subsumed_eraseNextLocal
    {J : Judgement Clock Var} {Φ Φ' : TransitionForm Clock Var}
    {N N' : StateForm Clock Var} (hsub : Φ ⊑ Φ')
    (hN : Φ.nextPart = some N) (hN' : Φ'.nextPart = some N')
    (hJ : J ∉ N.locals) : Φ ⊑ Φ'.eraseNextLocal J := by
  refine ⟨hsub.requiredResets, hsub.currentConstraints, hsub.currentResets,
    hsub.currentLocals, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [eraseNextLocal, hN']
  · simpa [eraseNextLocal, eraseStateLocal, hN'] using hsub.nextConstraints
  · simpa [eraseNextLocal, eraseStateLocal, hN'] using hsub.nextResets
  · intro A B hA hB
    have hB' : B = eraseStateLocal J N' := by
      have : some (eraseStateLocal J N') = some B := by
        simpa [eraseNextLocal, hN'] using hB
      exact (Option.some.inj this).symm
    subst B
    have hA' : A = N := by
      rw [hN] at hA
      exact (Option.some.inj hA).symm
    subst A
    intro K hK
    refine ⟨hsub.nextLocals N N' hN hN' hK, ?_⟩
    intro hKJ
    exact hJ (hKJ ▸ hK)
  · simpa [eraseNextLocal] using hsub.outerFresh
  · simpa [eraseNextLocal, eraseStateLocal, hN'] using hsub.nextFresh

/-- A source still subsumes a target after deleting a next-local judgement when
that judgement is absent from every next state carried by the source.  This
also covers a source with no next component. -/
theorem source_subsumed_eraseNextLocal_of_absent
    {J : Judgement Clock Var} {Φ Φ' : TransitionForm Clock Var}
    {N' : StateForm Clock Var} (hsub : Φ ⊑ Φ')
    (hN' : Φ'.nextPart = some N')
    (hJ : ∀ N, Φ.nextPart = some N → J ∉ N.locals) :
    Φ ⊑ Φ'.eraseNextLocal J := by
  refine ⟨hsub.requiredResets, hsub.currentConstraints, hsub.currentResets,
    hsub.currentLocals, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [eraseNextLocal, hN']
  · simpa [eraseNextLocal, eraseStateLocal, hN'] using hsub.nextConstraints
  · simpa [eraseNextLocal, eraseStateLocal, hN'] using hsub.nextResets
  · intro A B hA hB
    have hB' : B = eraseStateLocal J N' := by
      have : some (eraseStateLocal J N') = some B := by
        simpa [eraseNextLocal, hN'] using hB
      exact (Option.some.inj this).symm
    subst B
    intro K hK
    refine ⟨hsub.nextLocals A N' hA hN' hK, ?_⟩
    intro hKJ
    exact hJ A hA (hKJ ▸ hK)
  · simpa [eraseNextLocal] using hsub.outerFresh
  · simpa [eraseNextLocal, eraseStateLocal, hN'] using hsub.nextFresh

theorem not_subsumed_eraseNextLocal
    {J : Judgement Clock Var} {Φ : TransitionForm Clock Var}
    {N : StateForm Clock Var} (hN : Φ.nextPart = some N)
    (hJ : J ∈ N.locals) : ¬ (Φ ⊑ Φ.eraseNextLocal J) := by
  intro hsub
  have hshape : (Φ.eraseNextLocal J).nextPart = some (eraseStateLocal J N) := by
    simp [eraseNextLocal, hN]
  exact (hsub.nextLocals N _ hN hshape hJ).2 rfl

end TransitionForm

namespace ExpansionRules

/-- Every form on an expansion sequence is subsumed by its endpoint. -/
theorem ExpansionPath.subsumed {E : ExpansionRules Clock Var}
    {Φ Φ' : TransitionForm Clock Var} (hpath : E.ExpansionPath Φ Φ') : Φ ⊑ Φ' := by
  induction hpath with
  | refl => exact syntacticallySubsumed_refl ∅ _ (by simp)
  | step _ hexp _ ih => exact hexp.extension.trans ih

/-- A rule-closed satisfied form supplies a satisfied branch transition form whenever
the selected predicate has a rule. This is the semantic bridge needed by the
rule-specific evaluated-invariant theorems. -/
theorem RuleClosedFor.exists_satisfied_witness
    {E : ExpansionRules Clock Var} {p : IntervalPredicate Clock Var}
    {Φ : TransitionForm Clock Var} (hclosed : E.RuleClosedFor Φ p)
    (hhas : E.HasRule p) {σ : FiniteSignal Var}
    {P : IntervalPartition σ.domain} {α : ClockValuation Clock}
    {k : Judgement.Position P} (hΦ : Φ.Satisfies σ P α k) :
    ∃ R, E.rule p R ∧ ∃ Ψ ∈ R.branches, ∃ B,
      E.branchTransitionForm Φ.current.resets Ψ B ∧ (B ⊑ Φ) ∧
        B.Satisfies σ P α k := by
  rcases hclosed.2 with hnone | ⟨R, hR, Ψ, hΨ, B, hB, hBsub⟩
  · exact (hnone hhas).elim
  · exact ⟨R, hR, Ψ, hΨ, B, hB, hBsub,
      transitionForm_subsumption_sound hBsub hΦ⟩

/-- Every newly added predicate in the next component occurs in any anchored
branch witnessing target rule-closure.  As in the current-component case,
otherwise deleting that occurrence would contradict expansion minimality. -/
theorem PExpansion.newNextPredicate_mem_witnessBranch
    {E : ExpansionRules Clock Var} {p q : IntervalPredicate Clock Var}
    {Φ Φ' : TransitionForm Clock Var} {N N' : StateForm Clock Var}
    (hopen : ¬ E.RuleClosedFor Φ p) (hexp : E.PExpansion p Φ Φ')
    (hN : Φ.nextPart = some N) (hN' : Φ'.nextPart = some N')
    (hq' : Judgement.predicate q ∈ N'.locals)
    (hq : Judgement.predicate q ∉ N.locals)
    {R : ExpansionRule Clock Var} {Ψ : Judgement Clock Var}
    {B : TransitionForm Clock Var}
    (hR : E.rule p R) (hΨ : Ψ ∈ R.branches)
    (hB : E.branchTransitionForm Φ'.current.resets Ψ B) (hBsub : B ⊑ Φ') :
    ∃ NB, B.nextPart = some NB ∧ Judgement.predicate q ∈ NB.locals := by
  by_contra hqB
  rcases hexp.2 with hid | hnontrivial
  · exact hopen hid.1
  · rcases hnontrivial with ⟨_, hsub, _, hminimal⟩
    let Θ := Φ'.eraseNextLocal (Judgement.predicate q)
    have hΦΘ : Φ ⊑ Θ :=
      TransitionForm.source_subsumed_eraseNextLocal hsub hN hN' hq
    have hBΘ : B ⊑ Θ :=
      TransitionForm.source_subsumed_eraseNextLocal_of_absent hBsub hN' (by
        intro NB hBN hqNB
        exact hqB ⟨NB, hBN, hqNB⟩)
    have hclosedΘ : E.RuleClosedFor Θ p := by
      refine ⟨hexp.target_ruleClosed.1,
        Or.inr ⟨R, hR, Ψ, hΨ, B, hB, hBΘ⟩⟩
    have hΘΦ' : Θ ⊑ Φ' := TransitionForm.subsumed_eraseNextLocal _ _
    have hΦ'Θ : Φ' ⊑ Θ := hminimal Θ hΦΘ hclosedΘ hΘΦ'
    exact TransitionForm.not_subsumed_eraseNextLocal hN' hq' hΦ'Θ

/-- Variant of `newNextPredicate_mem_witnessBranch` for an expansion which
introduces the entire next component. -/
theorem PExpansion.newNextPredicate_mem_witnessBranch_of_source_absent
    {E : ExpansionRules Clock Var} {p q : IntervalPredicate Clock Var}
    {Φ Φ' : TransitionForm Clock Var} {N' : StateForm Clock Var}
    (hexp : E.PExpansion p Φ Φ')
    (hnone : Φ.nextPart = none) (hN' : Φ'.nextPart = some N')
    (hq' : Judgement.predicate q ∈ N'.locals)
    {R : ExpansionRule Clock Var} {Ψ : Judgement Clock Var}
    {B : TransitionForm Clock Var}
    (hR : E.rule p R) (hΨ : Ψ ∈ R.branches)
    (hB : E.branchTransitionForm Φ'.current.resets Ψ B) (hBsub : B ⊑ Φ') :
    ∃ NB, B.nextPart = some NB ∧ Judgement.predicate q ∈ NB.locals := by
  by_contra hqB
  rcases hexp.2 with hid | hnontrivial
  · rw [hid.2, hnone] at hN'
    cases hN'
  · rcases hnontrivial with ⟨_, hsub, _, hminimal⟩
    let Θ := Φ'.eraseNextLocal (Judgement.predicate q)
    have hΦΘ : Φ ⊑ Θ :=
      TransitionForm.source_subsumed_eraseNextLocal_of_absent hsub hN' (by
        intro N hN
        rw [hnone] at hN
        cases hN)
    have hBΘ : B ⊑ Θ :=
      TransitionForm.source_subsumed_eraseNextLocal_of_absent hBsub hN' (by
        intro NB hBN hqNB
        exact hqB ⟨NB, hBN, hqNB⟩)
    have hclosedΘ : E.RuleClosedFor Θ p := by
      refine ⟨hexp.target_ruleClosed.1,
        Or.inr ⟨R, hR, Ψ, hΨ, B, hB, hBΘ⟩⟩
    have hΘΦ' : Θ ⊑ Φ' := TransitionForm.subsumed_eraseNextLocal _ _
    have hΦ'Θ : Φ' ⊑ Θ := hminimal Θ hΦΘ hclosedΘ hΘΦ'
    exact TransitionForm.not_subsumed_eraseNextLocal hN' hq' hΦ'Θ

/-- Every predicate in the next component contributed by an anchored rule
branch has `Property`. -/
def NextBranchesPreserve
    (E : ExpansionRules Clock Var) (p : IntervalPredicate Clock Var)
    (Φ : TransitionForm Clock Var)
    (Property : IntervalPredicate Clock Var → Prop) : Prop :=
  ∀ {R Ψ B NB}, E.rule p R → Ψ ∈ R.branches →
    E.branchTransitionForm Φ.current.resets Ψ B → (B ⊑ Φ) → B.nextPart = some NB →
      ∀ q, Judgement.predicate q ∈ NB.locals → Property q

/-- Branch invariant condition for the residual form of Proposition 3.14.
It is stated for an arbitrary incoming valuation so it can be instantiated
after the enclosing transition-form resets have been applied. -/
def PreservesEvaluatedInvariant (E : ExpansionRules Clock Var) : Prop :=
  ∀ {p R Ψ}, E.rule p R → Ψ ∈ R.branches →
    ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
      (β : ClockValuation Clock) (k : Judgement.Position P),
      (∀ hk : k.1 < P.size,
        IntervalPredicate.Invariant (P.interval ⟨k.1, hk⟩) β p) →
      Judgement.NonPredicateSatisfies σ P β k Ψ →
      Judgement.EvaluatedInvariant σ P β k Ψ

/-- Concrete current-branch obligation obtained from rule-level invariant
preservation and satisfaction of the expanded target form. -/
theorem PreservesEvaluatedInvariant.currentBranches
    {E : ExpansionRules Clock Var} (hrules : E.PreservesEvaluatedInvariant)
    {p : IntervalPredicate Clock Var} {σ : FiniteSignal Var}
    {Φ : TransitionForm Clock Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : Judgement.Position P}
    (hk : k.1 < P.size) (hΦ : Φ.NonPredicateSatisfies σ P α k)
    (hp : IntervalPredicate.Invariant (P.interval ⟨k.1, hk⟩)
      (Φ.current.resets.apply α) p) :
    E.BranchesPreserve p Φ
      (IntervalPredicate.Invariant (P.interval ⟨k.1, hk⟩)
        (Φ.current.resets.apply α)) := by
  intro R Ψ B hR hΨ hB hBsub q hq
  have hBs : B.NonPredicateSatisfies σ P α k :=
    transitionForm_nonPredicate_subsumption_sound hBsub hΦ
  have hraw : Judgement.NonPredicateSatisfies σ P (Φ.current.resets.apply α) k Ψ :=
    (E.branchTransitionForm_nonPredicateSatisfies_iff hB σ P α k).1 hBs
  have heval : Judgement.EvaluatedInvariant σ P
      (Φ.current.resets.apply α) k Ψ :=
    hrules hR hΨ σ P (Φ.current.resets.apply α) k
      (fun hk' => by simpa using hp) hraw
  have hBinv := E.branchTransitionForm_currentInvariant hB σ P α k hk heval
  exact hBsub.currentInvariant_of_source (P.interval ⟨k.1, hk⟩) α hBinv hq

/-- Concrete next-branch obligation obtained from the same rule-level theorem.
The final transport accounts for both outer and inner reset extensions. -/
theorem PreservesEvaluatedInvariant.nextBranches
    {E : ExpansionRules Clock Var} (hrules : E.PreservesEvaluatedInvariant)
    {p : IntervalPredicate Clock Var} {σ : FiniteSignal Var}
    {Φ : TransitionForm Clock Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : Judgement.Position P}
    (hnext : k.1 + 1 < P.size) (hΦ : Φ.NonPredicateSatisfies σ P α k)
    (hp : IntervalPredicate.Invariant (P.interval ⟨k.1, by omega⟩)
      (Φ.current.resets.apply α) p) {N' : StateForm Clock Var}
    (hN' : Φ.nextPart = some N') :
    E.NextBranchesPreserve p Φ
      (IntervalPredicate.Invariant (P.interval ⟨k.1 + 1, hnext⟩)
        (N'.resets.apply (ClockResetSet.elapse (Φ.current.resets.apply α)
          (Judgement.duration P ⟨k.1, by omega⟩)))) := by
  intro R Ψ B NB hR hΨ hB hBsub hBN q hq
  have hBs : B.NonPredicateSatisfies σ P α k :=
    transitionForm_nonPredicate_subsumption_sound hBsub hΦ
  have hraw : Judgement.NonPredicateSatisfies σ P (Φ.current.resets.apply α) k Ψ :=
    (E.branchTransitionForm_nonPredicateSatisfies_iff hB σ P α k).1 hBs
  have heval : Judgement.EvaluatedInvariant σ P
      (Φ.current.resets.apply α) k Ψ :=
    hrules hR hΨ σ P (Φ.current.resets.apply α) k
      (fun hk => by simpa using hp) hraw
  have hBinv := E.branchTransitionForm_nextInvariant hB σ P α k hnext NB hBN heval
  exact hBsub.nextInvariant_of_source P α k hnext hBN hN' hBinv hq

/-- Current-part specialization of Proposition 4.16. Existing
predicates use subsumption freshness; newly introduced predicates use the
branch transition form invariant theorem. -/
theorem PExpansion.preservesCurrentInvariant
    {E : ExpansionRules Clock Var} {p : IntervalPredicate Clock Var}
    {Φ Φ' : TransitionForm Clock Var}
    (hexp : E.PExpansion p Φ Φ') (J : MarkedInterval)
    (α : ClockValuation Clock)
    (hinv : Judgement.SetInvariant J (Φ.current.resets.apply α)
      Φ.current.locals)
    (hbranches : E.BranchesPreserve p Φ'
      (IntervalPredicate.Invariant J (Φ'.current.resets.apply α))) :
    Judgement.SetInvariant J (Φ'.current.resets.apply α)
      Φ'.current.locals := by
  have hold : AllCurrentPredicates Φ
      (IntervalPredicate.Invariant J (Φ'.current.resets.apply α)) := by
    intro q hq
    exact hexp.extension.currentInvariant_of_source J α hinv hq
  exact hexp.preservesAllCurrentPredicates hold hbranches

/-- Next-part specialization of Proposition 4.16. Existing next
predicates are transported through the two fresh reset extensions; a newly
introduced predicate is supplied by the branch transition form witnessing closure. -/
theorem PExpansion.preservesNextInvariant
    {E : ExpansionRules Clock Var} {p : IntervalPredicate Clock Var}
    {σ : FiniteSignal Var} {Φ Φ' : TransitionForm Clock Var}
    (hexp : E.PExpansion p Φ Φ') (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P)
    (hnext : k.1 + 1 < P.size)
    {N N' : StateForm Clock Var} (hN : Φ.nextPart = some N)
    (hN' : Φ'.nextPart = some N')
    (hinv : Judgement.SetInvariant (P.interval ⟨k.1 + 1, by omega⟩)
      (N.resets.apply (ClockResetSet.elapse (Φ.current.resets.apply α)
        (Judgement.duration P ⟨k.1, by omega⟩))) N.locals)
    (hbranches : E.NextBranchesPreserve p Φ'
      (IntervalPredicate.Invariant (P.interval ⟨k.1 + 1, by omega⟩)
        (N'.resets.apply (ClockResetSet.elapse (Φ'.current.resets.apply α)
          (Judgement.duration P ⟨k.1, by omega⟩))))) :
    Judgement.SetInvariant (P.interval ⟨k.1 + 1, by omega⟩)
      (N'.resets.apply (ClockResetSet.elapse (Φ'.current.resets.apply α)
        (Judgement.duration P ⟨k.1, by omega⟩))) N'.locals := by
  intro q hq'
  by_cases hq : Judgement.predicate q ∈ N.locals
  · exact hexp.extension.nextInvariant_of_source P α k hnext hN hN' hinv hq
  · rcases hexp.2 with ⟨_, rfl⟩ | hnontrivial
    · have hNN' : N = N' := Option.some.inj (hN.symm.trans hN')
      subst N'
      exact (hq hq').elim
    · rcases hnontrivial.2.2.1.2 with
        hnorule | ⟨R, hR, Ψ, hΨ, B, hB, hBsub⟩
      · exact (hnontrivial.1 ⟨hexp.1, Or.inl hnorule⟩).elim
      · obtain ⟨NB, hBN, hqNB⟩ :=
          hexp.newNextPredicate_mem_witnessBranch hnontrivial.1 hN hN'
            hq' hq hR hΨ hB hBsub
        exact hbranches hR hΨ hB hBsub hBN q hqNB

/-- If an expansion introduces the whole next component, all of its predicate
invariants come from the branch transition form; there are no inherited next-local
obligations. -/
theorem PExpansion.preservesNextInvariant_of_source_absent
    {E : ExpansionRules Clock Var} {p : IntervalPredicate Clock Var}
    {σ : FiniteSignal Var} {Φ Φ' : TransitionForm Clock Var}
    (hexp : E.PExpansion p Φ Φ') (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P)
    (hnext : k.1 + 1 < P.size) (hnone : Φ.nextPart = none)
    {N' : StateForm Clock Var} (hN' : Φ'.nextPart = some N')
    (hbranches : E.NextBranchesPreserve p Φ'
      (IntervalPredicate.Invariant (P.interval ⟨k.1 + 1, by omega⟩)
        (N'.resets.apply (ClockResetSet.elapse (Φ'.current.resets.apply α)
          (Judgement.duration P ⟨k.1, by omega⟩))))) :
    Judgement.SetInvariant (P.interval ⟨k.1 + 1, by omega⟩)
      (N'.resets.apply (ClockResetSet.elapse (Φ'.current.resets.apply α)
        (Judgement.duration P ⟨k.1, by omega⟩))) N'.locals := by
  intro q hq'
  rcases hexp.2 with ⟨_, rfl⟩ | hnontrivial
  · simp [hnone] at hN'
  · rcases hnontrivial.2.2.1.2 with
      hnorule | ⟨R, hR, Ψ, hΨ, B, hB, hBsub⟩
    · exact (hnontrivial.1 ⟨hexp.1, Or.inl hnorule⟩).elim
    · obtain ⟨NB, hBN, hqNB⟩ :=
        hexp.newNextPredicate_mem_witnessBranch_of_source_absent
          hnone hN' hq' hR hΨ hB hBsub
      exact hbranches hR hΨ hB hBsub hBN q hqNB

/-- Unified next-component preservation, covering both an inherited next
state and a next state introduced by the expansion. -/
theorem PExpansion.preservesNextInvariantAt
    {E : ExpansionRules Clock Var} {p : IntervalPredicate Clock Var}
    {σ : FiniteSignal Var} {Φ Φ' : TransitionForm Clock Var}
    (hexp : E.PExpansion p Φ Φ') (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P)
    (hnext : k.1 + 1 < P.size)
    (hinv : Φ.NextInvariantAt P α k hnext)
    (hbranches : ∀ N', Φ'.nextPart = some N' → E.NextBranchesPreserve p Φ'
      (IntervalPredicate.Invariant (P.interval ⟨k.1 + 1, hnext⟩)
        (N'.resets.apply (ClockResetSet.elapse (Φ'.current.resets.apply α)
          (Judgement.duration P ⟨k.1, by omega⟩))))) :
    Φ'.NextInvariantAt P α k hnext := by
  intro N' hN'
  cases hN : Φ.nextPart with
  | none =>
      exact hexp.preservesNextInvariant_of_source_absent P α k hnext hN hN'
        (hbranches N' hN')
  | some N =>
      exact hexp.preservesNextInvariant P α k hnext hN hN'
        (hinv N hN) (hbranches N' hN')

/-- Proposition 4.16 at the transition-form abstraction
boundary. Rule-specific work is isolated in the two branch hypotheses. -/
theorem PExpansion.preservesInvariantAt
    {E : ExpansionRules Clock Var} {p : IntervalPredicate Clock Var}
    {σ : FiniteSignal Var} {Φ Φ' : TransitionForm Clock Var}
    (hexp : E.PExpansion p Φ Φ') (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P)
    (hk : k.1 < P.size) (hinv : Φ.InvariantAt P α k hk)
    (hcurrent : E.BranchesPreserve p Φ'
      (IntervalPredicate.Invariant (P.interval ⟨k.1, by omega⟩)
        (Φ'.current.resets.apply α)))
    (hnextBranches : ∀ (hnext : k.1 + 1 < P.size) N', Φ'.nextPart = some N' →
      E.NextBranchesPreserve p Φ'
      (IntervalPredicate.Invariant (P.interval ⟨k.1 + 1, hnext⟩)
        (N'.resets.apply (ClockResetSet.elapse (Φ'.current.resets.apply α)
          (Judgement.duration P ⟨k.1, by omega⟩))))) :
    Φ'.InvariantAt P α k hk := by
  exact ⟨hexp.preservesCurrentInvariant (P.interval ⟨k.1, by omega⟩) α
      hinv.1 hcurrent,
    fun hnext => hexp.preservesNextInvariantAt P α k hnext
      (hinv.2 hnext) (hnextBranches hnext)⟩

/-- Proposition 4.16 with its branch obligations
discharged by the rule family's rule-level theorem. Satisfaction of the
expanded form supplies satisfaction of every subsumed witness branch. -/
theorem PExpansion.preservesInvariantAt_of_ruleInvariant
    {E : ExpansionRules Clock Var} (hrules : E.PreservesEvaluatedInvariant)
    {p : IntervalPredicate Clock Var} {σ : FiniteSignal Var}
    {Φ Φ' : TransitionForm Clock Var} (hexp : E.PExpansion p Φ Φ')
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P) (hk : k.1 < P.size)
    (hΦ' : Φ'.NonPredicateSatisfies σ P α k) (hinv : Φ.InvariantAt P α k hk) :
    Φ'.InvariantAt P α k hk := by
  have hp : IntervalPredicate.Invariant (P.interval ⟨k.1, by omega⟩)
      (Φ'.current.resets.apply α) p :=
    hexp.extension.currentInvariant_of_source
      (P.interval ⟨k.1, by omega⟩) α hinv.1 hexp.1
  apply hexp.preservesInvariantAt P α k hk hinv
  · exact hrules.currentBranches (by omega) hΦ' hp
  · intro hnext N' hN'
    exact hrules.nextBranches hnext hΦ' hp hN'

/-- Residual invariant preservation along a finite expansion path.
The two hypotheses are precisely the rule-specific current and next branch
obligations needed at each target form. -/
theorem ExpansionPath.preservesInvariantAt
    {E : ExpansionRules Clock Var} {σ : FiniteSignal Var}
    {Φ₀ Φ₁ : TransitionForm Clock Var}
    (hpath : E.ExpansionPath Φ₀ Φ₁) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P)
    (hk : k.1 < P.size)
    (hcurrent : ∀ {p : IntervalPredicate Clock Var} {Φ Φ'},
      (¬ E.RuleClosedFor Φ p) → E.PExpansion p Φ Φ' →
      E.BranchesPreserve p Φ'
        (IntervalPredicate.Invariant (P.interval ⟨k.1, by omega⟩)
          (Φ'.current.resets.apply α)))
    (hnextBranches : ∀ {p : IntervalPredicate Clock Var} {Φ Φ'},
      (¬ E.RuleClosedFor Φ p) → E.PExpansion p Φ Φ' →
      ∀ (hnext : k.1 + 1 < P.size) N', Φ'.nextPart = some N' → E.NextBranchesPreserve p Φ'
        (IntervalPredicate.Invariant (P.interval ⟨k.1 + 1, hnext⟩)
          (N'.resets.apply (ClockResetSet.elapse (Φ'.current.resets.apply α)
            (Judgement.duration P ⟨k.1, by omega⟩)))))
    (hinv : Φ₀.InvariantAt P α k hk) :
    Φ₁.InvariantAt P α k hk := by
  apply hpath.preserve (Property := fun Φ => Φ.InvariantAt P α k hk) ?_ hinv
  intro p Φ Φ' hopen hexp hΦ
  exact hexp.preservesInvariantAt P α k hk hΦ
    (hcurrent hopen hexp) (hnextBranches hopen hexp)

/-- Guard-only invariant preservation along a complete expansion sequence,
including the last interval of the partition. -/
theorem ExpansionPath.preservesInvariantAt_of_ruleInvariant
    {E : ExpansionRules Clock Var} (hrules : E.PreservesEvaluatedInvariant)
    {σ : FiniteSignal Var} {Φ Φ' : TransitionForm Clock Var}
    (hpath : E.ExpansionPath Φ Φ') (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P) (hk : k.1 < P.size)
    (hΦ' : Φ'.NonPredicateSatisfies σ P α k) (hinv : Φ.InvariantAt P α k hk) :
    Φ'.InvariantAt P α k hk := by
  induction hpath with
  | refl => exact hinv
  | step _ hexp tail ih =>
      apply ih hΦ'
      exact hexp.preservesInvariantAt_of_ruleInvariant hrules P α k hk
        (transitionForm_nonPredicate_subsumption_sound tail.subsumed hΦ') hinv

/-- Residual form of Corollary C.16 under the current and next branch
invariant conditions. -/
theorem IsClosure.preservesInvariantAt
    {E : ExpansionRules Clock Var} {σ : FiniteSignal Var}
    {Φ Φc : TransitionForm Clock Var} (hclosure : E.IsClosure Φ Φc)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P) (hk : k.1 < P.size)
    (hcurrent : ∀ {p : IntervalPredicate Clock Var} {Θ Θ'},
      (¬ E.RuleClosedFor Θ p) → E.PExpansion p Θ Θ' →
      E.BranchesPreserve p Θ'
        (IntervalPredicate.Invariant (P.interval ⟨k.1, by omega⟩)
          (Θ'.current.resets.apply α)))
    (hnextBranches : ∀ {p : IntervalPredicate Clock Var} {Θ Θ'},
      (¬ E.RuleClosedFor Θ p) → E.PExpansion p Θ Θ' →
      ∀ (hnext : k.1 + 1 < P.size) N', Θ'.nextPart = some N' → E.NextBranchesPreserve p Θ'
        (IntervalPredicate.Invariant (P.interval ⟨k.1 + 1, hnext⟩)
          (N'.resets.apply (ClockResetSet.elapse (Θ'.current.resets.apply α)
            (Judgement.duration P ⟨k.1, by omega⟩)))))
    (hinv : Φ.InvariantAt P α k hk) :
    Φc.InvariantAt P α k hk :=
  hclosure.expansionPath.preservesInvariantAt P α k hk hcurrent
    hnextBranches hinv

/-- Residual closure invariant from the non-predicate branch conditions. -/
theorem IsClosure.preservesInvariantAt_of_ruleInvariant
    {E : ExpansionRules Clock Var} (hrules : E.PreservesEvaluatedInvariant)
    {σ : FiniteSignal Var} {Φ Φc : TransitionForm Clock Var}
    (hclosure : E.IsClosure Φ Φc) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P) (hk : k.1 < P.size)
    (hΦc : Φc.NonPredicateSatisfies σ P α k) (hinv : Φ.InvariantAt P α k hk) :
    Φc.InvariantAt P α k hk :=
  hclosure.expansionPath.preservesInvariantAt_of_ruleInvariant hrules P α k hk hΦc hinv

end ExpansionRules

end STLTableau
