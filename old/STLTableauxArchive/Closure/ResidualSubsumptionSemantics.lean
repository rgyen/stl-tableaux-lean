/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Semantics.ResidualJudgementEquivalences
import STLTableauxArchive.Closure.Residual.Closure
import STLTableauxArchive.Closure.Residual.ResidualExpansionRanking

/-! Semantic subsumption and conjunction for residual transition forms. -/
namespace STLTableau
open scoped STL
variable {Clock Var : Type*}

/-- The state-form fragment of semantic subsumption.  This is also useful
independently for the current and next components of a transition form. -/
theorem StateForm.satisfies_of_extension
    {S₁ S₂ : StateForm Clock Var}
    (hC : S₁.constraints ⊆ S₂.constraints)
    (hΛ : S₁.resets.Subset S₂.resets)
    (hL : S₁.locals ⊆ S₂.locals)
    (hfresh : Disjoint (S₂.resets.clocks \ S₁.resets.clocks)
      (⋃ Ψ ∈ S₁.locals, Ψ.freeClocks \ S₁.resets.clocks))
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : Judgement.Position P}
    (h₂ : S₂.Satisfies σ P α k) : S₁.Satisfies σ P α k := by
  refine ⟨fun g hg => h₂.1 g (hC hg), ?_⟩
  intro Ψ hΨ
  have hsat₂ := h₂.2 Ψ (hL hΨ)
  apply (Judgement.satisfies_congr_of_agree (σ := σ) (P := P) (k := k) ?_).1 hsat₂
  intro c hc
  apply ClockResetSet.apply_eq_of_subset_of_not_extra hΛ α
  intro hextra
  exact Set.disjoint_left.1 hfresh hextra
    (Set.mem_iUnion.2 ⟨Ψ, Set.mem_iUnion.2 ⟨hΨ, ⟨hc, hextra.2⟩⟩⟩)

/-- Satisfaction of two compatible state forms combines into satisfaction
of their componentwise union. -/
theorem StateForm.satisfies_union_of (S T : StateForm Clock Var)
    (hcon : S.resets.Consistent T.resets)
    (hfreshS : Disjoint (T.resets.clocks \ S.resets.clocks)
      (⋃ l ∈ S.locals, l.freeClocks \ S.resets.clocks))
    (hfreshT : Disjoint (S.resets.clocks \ T.resets.clocks)
      (⋃ l ∈ T.locals, l.freeClocks \ T.resets.clocks))
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : Judgement.Position P}
    (hS : S.Satisfies σ P α k) (hT : T.Satisfies σ P α k) :
    (S.union T).Satisfies σ P α k := by
  refine ⟨?_, ?_⟩
  · intro g hg
    exact hg.elim (hS.1 g) (hT.1 g)
  · intro l hl
    rcases hl with hl | hl
    · have hs := hS.2 l hl
      apply (Judgement.satisfies_congr_of_agree
        (σ := σ) (P := P) (k := k) ?_).2 hs
      intro c hc
      apply ClockResetSet.apply_eq_of_subset_of_not_extra
        (ClockResetSet.subset_union_left S.resets T.resets) α
      intro hextra
      have hcT : c ∈ T.resets.clocks := by
        rw [ClockResetSet.clocks_union] at hextra
        exact hextra.1.resolve_left hextra.2
      exact Set.disjoint_left.1 hfreshS ⟨hcT, hextra.2⟩
        (Set.mem_iUnion₂.2 ⟨l, hl, ⟨hc, hextra.2⟩⟩)
    · have ht := hT.2 l hl
      apply (Judgement.satisfies_congr_of_agree
        (σ := σ) (P := P) (k := k) ?_).2 ht
      intro c hc
      by_cases hcT : c ∈ T.resets.clocks
      · exact ClockResetSet.apply_union_eq_right_of_consistent
          S.resets T.resets hcon α hcT
      · have hcS : c ∉ S.resets.clocks := by
          intro hcS
          exact Set.disjoint_left.1 hfreshT ⟨hcS, hcT⟩
            (Set.mem_iUnion₂.2 ⟨l, hl, ⟨hc, hcT⟩⟩)
        exact ClockResetSet.apply_union_eq_right_of_not_mem
          S.resets T.resets α hcS

/-- Residual form of Lemma 4.5: syntactic subsumption is semantically
sound.  The required-reset parameter does not affect this direction. -/
theorem transitionForm_subsumption_sound {Y : Set Clock}
    {Φ₁ Φ₂ : TransitionForm Clock Var} (hsub : Φ₁ ⊑[Y] Φ₂)
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : Judgement.Position P}
    (h₂ : Φ₂.Satisfies σ P α k) : Φ₁.Satisfies σ P α k := by
  have hcurrentFresh : Disjoint
      (Φ₂.current.resets.clocks \ Φ₁.current.resets.clocks)
      (⋃ Ψ ∈ Φ₁.current.locals,
        Ψ.freeClocks \ Φ₁.current.resets.clocks) := by
    apply hsub.outerFresh.mono_right
    rintro c hc
    obtain ⟨Ψ, hΨ, hc, hcr⟩ := Set.mem_iUnion₂.1 hc
    exact ⟨Or.inl (Set.mem_iUnion₂.2 ⟨Ψ, hΨ, hc⟩), hcr⟩
  have hstate₁ : Φ₁.current.Satisfies σ P α k :=
    StateForm.satisfies_of_extension hsub.currentConstraints hsub.currentResets
      hsub.currentLocals hcurrentFresh ⟨h₂.1, h₂.2.1⟩
  refine ⟨hstate₁.1, hstate₁.2, ?_⟩
  cases h₁ : Φ₁.nextPart with
  | none => simp
  | some N₁ =>
      have hsome₂ : Φ₂.nextPart.isSome = true := by
        exact hsub.nextShape (by simp [h₁])
      obtain ⟨N₂, h₂next⟩ := Option.isSome_iff_exists.mp hsome₂
      simp only [TransitionForm.Satisfies, h₂next] at h₂
      simp only
      by_cases hk : k.1 < P.size
      · simp only [dif_pos hk] at h₂ ⊢
        let δ := Judgement.duration P ⟨k.1, hk⟩
        let β₁ := ClockResetSet.elapse (Φ₁.current.resets.apply α) δ
        let β₂ := ClockResetSet.elapse (Φ₂.current.resets.apply α) δ
        have hN₂ : N₂.Satisfies σ P β₂ ⟨k.1 + 1, by omega⟩ := by
          simpa [β₂, δ] using h₂.2.2
        have hN₁₂ : N₁.Satisfies σ P β₂ ⟨k.1 + 1, by omega⟩ :=
          StateForm.satisfies_of_extension
            (hsub.nextConstraints N₁ N₂ h₁ h₂next)
            (hsub.nextResets N₁ N₂ h₁ h₂next)
            (hsub.nextLocals N₁ N₂ h₁ h₂next)
            (hsub.nextFresh N₁ N₂ h₁ h₂next) hN₂
        have hagree : ∀ c ∈ N₁.freeClocks, β₂ c = β₁ c :=
          fun _ hc => hsub.next_incoming_agree h₁ α δ hc
        exact (StateForm.satisfies_congr_of_agree N₁ hagree σ P
          ⟨k.1 + 1, by omega⟩).1 hN₁₂
      · simp only [dif_neg hk] at h₂
        exact False.elim h₂.2.2

/-- Semantic projection from a normalized union to both of its inputs. The
two subsumption witnesses package precisely the consistency/freshness side
conditions established during alpha-conversion. -/
theorem TransitionForm.satisfies_left_and_right_of_union
    {Φ Ψ : TransitionForm Clock Var}
    (hleft : Φ ⊑ Φ.union Ψ) (hright : Ψ ⊑ Φ.union Ψ)
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : Judgement.Position P}
    (h : (Φ.union Ψ).Satisfies σ P α k) :
    Φ.Satisfies σ P α k ∧ Ψ.Satisfies σ P α k :=
  ⟨transitionForm_subsumption_sound hleft h,
    transitionForm_subsumption_sound hright h⟩

/-- Converse semantic merge for transition forms. The subsumption witnesses
carry outer/next freshness; reset consistency is used by the state-form union
at both levels. -/
theorem TransitionForm.satisfies_union_of
    (Φ Ψ : TransitionForm Clock Var)
    (hleft : Φ ⊑ Φ.union Ψ) (hright : Ψ ⊑ Φ.union Ψ)
    (hcurrentCon : Φ.current.resets.Consistent Ψ.current.resets)
    (hnextCon : ∀ N₁ N₂, Φ.nextPart = some N₁ → Ψ.nextPart = some N₂ →
      N₁.resets.Consistent N₂.resets)
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : Judgement.Position P}
    (hΦ : Φ.Satisfies σ P α k) (hΨ : Ψ.Satisfies σ P α k) :
    (Φ.union Ψ).Satisfies σ P α k := by
  have hfreshΦ : Disjoint
      (Ψ.current.resets.clocks \ Φ.current.resets.clocks)
      (⋃ l ∈ Φ.current.locals, l.freeClocks \ Φ.current.resets.clocks) := by
    apply hleft.outerFresh.mono
    · intro c hc
      change c ∈ (Φ.current.resets.union Ψ.current.resets).clocks \
        Φ.current.resets.clocks
      rw [ClockResetSet.clocks_union]
      exact ⟨Or.inr hc.1, hc.2⟩
    · rintro c hc
      obtain ⟨l, hl, hc, hcr⟩ := Set.mem_iUnion₂.1 hc
      exact ⟨Or.inl (Set.mem_iUnion₂.2 ⟨l, hl, hc⟩), hcr⟩
  have hfreshΨ : Disjoint
      (Φ.current.resets.clocks \ Ψ.current.resets.clocks)
      (⋃ l ∈ Ψ.current.locals, l.freeClocks \ Ψ.current.resets.clocks) := by
    apply hright.outerFresh.mono
    · intro c hc
      change c ∈ (Φ.current.resets.union Ψ.current.resets).clocks \
        Ψ.current.resets.clocks
      rw [ClockResetSet.clocks_union]
      exact ⟨Or.inl hc.1, hc.2⟩
    · rintro c hc
      obtain ⟨l, hl, hc, hcr⟩ := Set.mem_iUnion₂.1 hc
      exact ⟨Or.inl (Set.mem_iUnion₂.2 ⟨l, hl, hc⟩), hcr⟩
  have hcurrent := StateForm.satisfies_union_of Φ.current Ψ.current
    hcurrentCon hfreshΦ hfreshΨ ⟨hΦ.1, hΦ.2.1⟩ ⟨hΨ.1, hΨ.2.1⟩
  refine ⟨hcurrent.1, hcurrent.2, ?_⟩
  cases h₁ : Φ.nextPart with
  | none =>
      cases h₂ : Ψ.nextPart with
      | none => simp [TransitionForm.union, unionNext, h₁, h₂]
      | some N₂ =>
          simp only [TransitionForm.Satisfies, h₂] at hΨ
          simp only [TransitionForm.union, unionNext, h₁, h₂]
          by_cases hk : k.1 < P.size
          · simp only [dif_pos hk] at hΨ ⊢
            exact (StateForm.satisfies_congr_of_agree N₂
              (fun _ hc => hright.next_incoming_agree h₂ α
                (Judgement.duration P ⟨k.1, hk⟩) hc) σ P
              ⟨k.1 + 1, by omega⟩).2 hΨ.2.2
          · simp only [dif_neg hk] at hΨ
            exact hΨ.2.2.elim
  | some N₁ =>
      cases h₂ : Ψ.nextPart with
      | none =>
          simp only [TransitionForm.Satisfies, h₁] at hΦ
          simp only [TransitionForm.union, unionNext, h₁, h₂]
          by_cases hk : k.1 < P.size
          · simp only [dif_pos hk] at hΦ ⊢
            exact (StateForm.satisfies_congr_of_agree N₁
              (fun _ hc => hleft.next_incoming_agree h₁ α
                (Judgement.duration P ⟨k.1, hk⟩) hc) σ P
              ⟨k.1 + 1, by omega⟩).2 hΦ.2.2
          · simp only [dif_neg hk] at hΦ
            exact hΦ.2.2.elim
      | some N₂ =>
          simp only [TransitionForm.Satisfies, h₁] at hΦ
          simp only [TransitionForm.Satisfies, h₂] at hΨ
          simp only [TransitionForm.union, unionNext, h₁, h₂]
          by_cases hk : k.1 < P.size
          · simp only [dif_pos hk] at hΦ hΨ ⊢
            let δ := Judgement.duration P ⟨k.1, hk⟩
            let β := ClockResetSet.elapse
              ((Φ.current.union Ψ.current).resets.apply α) δ
            have hN₁ : N₁.Satisfies σ P β ⟨k.1 + 1, by omega⟩ := by
              exact (StateForm.satisfies_congr_of_agree N₁
                (fun _ hc => hleft.next_incoming_agree h₁ α δ hc) σ P
                ⟨k.1 + 1, by omega⟩).2 hΦ.2.2
            have hN₂ : N₂.Satisfies σ P β ⟨k.1 + 1, by omega⟩ := by
              exact (StateForm.satisfies_congr_of_agree N₂
                (fun _ hc => hright.next_incoming_agree h₂ α δ hc) σ P
                ⟨k.1 + 1, by omega⟩).2 hΨ.2.2
            exact StateForm.satisfies_union_of N₁ N₂
              (hnextCon N₁ N₂ h₁ h₂)
              ((hleft.nextFresh N₁ (N₁.union N₂) h₁ (by
                simp [TransitionForm.union, unionNext, h₁, h₂])).mono_left (by
                  intro c hc
                  change c ∈ (N₁.resets.union N₂.resets).clocks \ N₁.resets.clocks
                  rw [ClockResetSet.clocks_union]
                  exact ⟨Or.inr hc.1, hc.2⟩))
              ((hright.nextFresh N₂ (N₁.union N₂) h₂ (by
                simp [TransitionForm.union, unionNext, h₁, h₂])).mono_left (by
                  intro c hc
                  change c ∈ (N₁.resets.union N₂.resets).clocks \ N₂.resets.clocks
                  rw [ClockResetSet.clocks_union]
                  exact ⟨Or.inl hc.1, hc.2⟩))
              hN₁ hN₂
          · simp only [dif_neg hk] at hΦ
            exact hΦ.2.2.elim

/-- Semantic equivalence of the normalized transition union with conjunction
of its two inputs, under the alpha-conversion side conditions. -/
theorem TransitionForm.satisfies_union_iff
    (Φ Ψ : TransitionForm Clock Var)
    (hleft : Φ ⊑ Φ.union Ψ) (hright : Ψ ⊑ Φ.union Ψ)
    (hcurrentCon : Φ.current.resets.Consistent Ψ.current.resets)
    (hnextCon : ∀ N₁ N₂, Φ.nextPart = some N₁ → Ψ.nextPart = some N₂ →
      N₁.resets.Consistent N₂.resets)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P) :
    (Φ.union Ψ).Satisfies σ P α k ↔
      Φ.Satisfies σ P α k ∧ Ψ.Satisfies σ P α k := by
  constructor
  · exact Φ.satisfies_left_and_right_of_union hleft hright
  · rintro ⟨hΦ, hΨ⟩
    exact Φ.satisfies_union_of Ψ hleft hright hcurrentCon hnextCon hΦ hΨ

end STLTableau
