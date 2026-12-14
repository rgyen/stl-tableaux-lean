/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Correctness.RawFiniteTableau

namespace STLTableau.Section4.RawFiniteness.Unrestricted
open Finiteness Section3 ResetTrimming
open scoped STL
local notation "StateForm" => Section3.StateForm
variable {Var : Type*}

/-! A syntactic comparison: the rules alone permit both sources.
Use four distinct names, expand a plain opening and a pre-existing
two-clock predicate independently, and defer both to the next position.
This is a completed derivation, without a semantic selection hypothesis. -/
section
open CompletedDerivation

private theorem defer_pair (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) :
    (∃ K, RawBranch (.upper (0 : ℕ) ● kind I φ) (.next K) ∧ syntaxClocks K ⊆ {0,1}) ∧
    (∃ K, RawBranch (.bounded (2 : ℕ) 3 ● ● kind I φ) (.next K) ∧ syntaxClocks K ⊆ {2,3}) := by
  cases I with
  | bounded I =>
    cases kind with
    | always =>
      constructor
      · exact ⟨_, RawBranch.finite (.upperAlways 0 1 ● I φ (by decide))
          (B := ExpansionRule.upperAlways_defer 0 1 ● ○ I φ) (List.mem_cons_self ..), by
          simp [Section3.Judgement.ofFinite, Section3.Predicate.ofFinite,
            syntaxClocks, Set.subset_def, STLTableau.Judgement.markedLT_eq_clock]⟩
      · exact ⟨_, RawBranch.finite (.boundedAlways 2 3 ● ● I φ (by decide))
          (B := ExpansionRule.boundedAlways_defer 2 3 ● ● ○ I φ) (List.mem_cons_self ..), by
          simp [Section3.Judgement.ofFinite, Section3.Predicate.ofFinite,
            syntaxClocks, Set.subset_def, STLTableau.Judgement.markedLT_eq_clock]⟩
    | eventually =>
      constructor
      · exact ⟨_, RawBranch.finite (.upperEventually 0 1 ● I φ (by decide))
          (B := ExpansionRule.upperEventually_defer 0 1 ● ○ I φ) (List.mem_cons_self ..), by
          simp [Section3.Judgement.ofFinite, Section3.Predicate.ofFinite,
            syntaxClocks, Set.subset_def, STLTableau.Judgement.markedLT_eq_clock]⟩
      · exact ⟨_, RawBranch.finite (.boundedEventually 2 3 ● ● I φ (by decide))
          (B := ExpansionRule.boundedEventually_defer 2 3 ● ● ○ I φ) (List.mem_cons_self ..), by
          simp [Section3.Judgement.ofFinite, Section3.Predicate.ofFinite,
            syntaxClocks, Set.subset_def, STLTableau.Judgement.markedLT_eq_clock]⟩
  | unbounded I =>
    cases kind with
    | always =>
      constructor
      · exact ⟨_, RawBranch.infinite (.upperAlways 0 1 ● I φ (by decide))
          (B := UnboundedClocked.upperAlwaysDefer 0 1 ● ○ I φ) (List.mem_cons_self ..), by
          simp [Section3.Judgement.ofUnbounded, Section3.Predicate.ofUnbounded,
            syntaxClocks, Set.subset_def, UnboundedClocked.Node.lt]⟩
      · exact ⟨_, RawBranch.infinite (.boundedAlways 2 3 ● ● I φ (by decide))
          (B := UnboundedClocked.boundedAlwaysDefer 2 3 ● ● ○ I φ) (List.mem_cons_self ..), by
          simp [Section3.Judgement.ofUnbounded, Section3.Predicate.ofUnbounded,
            syntaxClocks, Set.subset_def, UnboundedClocked.Node.lt]⟩
    | eventually =>
      constructor
      · exact ⟨_, RawBranch.infinite (.upperEventually 0 1 ● I φ (by decide))
          (B := UnboundedClocked.upperEventuallyDefer 0 1 ● ○ I φ) (List.mem_cons_self ..), by
          simp [Section3.Judgement.ofUnbounded, Section3.Predicate.ofUnbounded,
            syntaxClocks]⟩
      · exact ⟨_, RawBranch.infinite (.boundedEventually 2 3 ● ● I φ (by decide))
          (B := UnboundedClocked.boundedEventuallyDefer 2 3 ● ● ○ I φ) (List.mem_cons_self ..), by
          simp [Section3.Judgement.ofUnbounded, Section3.Predicate.ofUnbounded,
            syntaxClocks]⟩

private theorem next_form {p : Predicate ℕ Var} {J : MixedJ ℕ Var}
    (h : RawBranch p (.next J)) :
    ∃ M, SafeNormalization (.next J) (.ofNextState M) := by
  obtain ⟨_, hn, _⟩ := h.safe_normalization
  cases hn with
  | next h e => exact ⟨_, .next h e⟩

private theorem combine {J K : MixedJ ℕ Var} {F G : StateForm ℕ Var}
    (h : SafeNormalization (.next J) (.ofNextState F))
    (d : syntaxClocks J ⊆ {0,1})
    (h' : SafeNormalization (.next K) (.ofNextState G))
    (d' : syntaxClocks K ⊆ {2,3})
    (p u q : Predicate ℕ Var)
    (hp : syntaxClocks (.predicate p) = ∅)
    (hu : syntaxClocks (.predicate u) = {0})
    (hq : syntaxClocks (.predicate q) = {2,3}) :
    ∃ Z, SafeNormalization
      (.conj (.conj (.predicate p) (.reset (ClockResetSet.singleton 0 0)
        (.conj (.conj (.predicate u) (.next J)) (.marker ●))))
        (.conj (.predicate q) (.next K))) Z := by
  have a := h.retain_source u (by
    apply Set.disjoint_left.mpr
    rintro _ ⟨_, hv⟩
    cases hv)
  have b := h'.retain_source q (by
    apply Set.disjoint_left.mpr
    rintro _ ⟨_, hv⟩
    cases hv)
  have c : SafeNormalization (Clock := ℕ) (Var := Var) (.marker ●) _ := .marker ●
  have ac := SafeNormalization.conj a c
    (NormalizationSupport.unionCompatible_of_disjoint_syntax a c (by simp [syntaxClocks]))
  have ac' := SafeNormalization.reset (ClockResetSet.singleton 0 0) ac
    (by simp [retainedSource, Section3.TransitionForm.union, Section3.TransitionForm.ofState,
      Section3.StateForm.ofLocal, Section3.StateForm.union, Section3.TransitionForm.ofNextState,
      Section3.StateForm.empty, Section3.StateForm.guardClocks])
  have ph : SafeNormalization (.predicate p) _ := .predicate p
  have pa := SafeNormalization.conj ph ac'
    (NormalizationSupport.unionCompatible_of_disjoint_syntax ph ac' (by simp [hp]))
  refine ⟨_, SafeNormalization.conj pa b
    (NormalizationSupport.unionCompatible_of_disjoint_syntax pa b ?_)⟩
  simp only [syntaxClocks, hp, hu, hq, ClockResetSet.clocks_singleton]
  simp only [Set.disjoint_left, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff,
    Set.mem_empty_iff_false, Set.subset_def] at d d' ⊢
  grind

theorem unrestricted_tree_both (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) :
    let p : Predicate ℕ Var := .plain (timedFormula kind I φ)
    let u : Predicate ℕ Var := .upper 0 ● kind I φ
    let q : Predicate ℕ Var := .bounded 2 3 ● ● kind I φ
    ∃ H A, Nonempty (Tree (.conj (.predicate p) (.predicate q)) H A) ∧
      u ∈ H.currentPredicates ∧ q ∈ H.currentPredicates ∧
      ∃ N F, RawCompletedDerivation.Admitted N F ∧
        Local.predicate u ∈ F.current.locals ∧ Local.predicate q ∈ F.current.locals := by
  intro p u q
  have opening : RawBranch p (.reset (ClockResetSet.singleton 0 0)
      (.conj (.predicate u) (.marker ●))) := by
    dsimp only [p,u]
    cases I with
    | bounded I =>
      cases kind with
      | always =>
        exact RawBranch.finite (.openAlways 0 I φ)
          (B := .reset (ClockResetSet.singleton 0 0)
            (.conj (.predicate (.upper 0 ● .always I φ)) (lty[●])))
          (by simp [ExpansionRule.openAlways])
      | eventually =>
        exact RawBranch.finite (.openEventually 0 I φ)
          (B := .reset (ClockResetSet.singleton 0 0)
            (.conj (.predicate (.upper 0 ● .eventually I φ)) (lty[●])))
          (by simp [ExpansionRule.openEventually])
    | unbounded a =>
      cases kind
      · exact RawBranch.opening 0 ● .always a φ
      · exact RawBranch.opening 0 ● .eventually a φ
  have fresh : ∀ (r : Predicate ℕ Var) B, FreshWithoutContext r B :=
    fun _ _ => Set.disjoint_left.mpr (fun _ hm hin => hm.2 hin)
  have na : ¬ p.IsAtomic := by cases kind <;> exact id
  obtain ⟨⟨K,hK,dk⟩,L,hL,dl⟩ := defer_pair kind I φ
  let t := Resolve.conj
    (.expandSolo opening na (fresh _ _)
      (.reset _ (.conj (.expandSolo hK (by exact id) (fresh _ _) (.leaf (.next K)))
        (.leaf (.marker ●)))))
    (.expandSolo hL (by exact id) (fresh _ _) (.leaf (.next L)))
  obtain ⟨_, hKN⟩ := next_form hK
  obtain ⟨_, hLN⟩ := next_form hL
  obtain ⟨F, hF⟩ := combine hKN dk hLN dl p u q rfl rfl rfl
  have ma := SafeNormalization.predicate p
  have mb := SafeNormalization.predicate q
  have hN := SafeNormalization.conj ma mb
    (NormalizationSupport.unionCompatible_of_disjoint_syntax ma mb
      (by simp [p, syntaxClocks]))
  have mk := SafeNormalization.marker (Clock := ℕ) (Var := Var) ●
  have am := SafeNormalization.conj hKN mk
    (NormalizationSupport.unionCompatible_of_disjoint_syntax hKN mk (by simp [syntaxClocks]))
  have arm := SafeNormalization.reset (ClockResetSet.singleton 0 0) am
    (by simp [Section3.TransitionForm.union, Section3.TransitionForm.ofState,
      Section3.StateForm.ofLocal, Section3.StateForm.union, Section3.TransitionForm.ofNextState,
      Section3.StateForm.empty, Section3.StateForm.guardClocks])
  have hA := SafeNormalization.conj arm hLN
    (NormalizationSupport.unionCompatible_of_disjoint_syntax arm hLN (by
      simp only [syntaxClocks, ClockResetSet.clocks_singleton]
      simp only [Set.disjoint_left, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff,
        Set.mem_empty_iff_false, Set.subset_def] at dk dl ⊢
      grind))
  have he := Option.some.inj (hA.normalizes.symm.trans (t.normalize_erased_of_full hF.normalizes))
  rw [he] at hA
  have had := RawCompletedDerivation.admitted_trim
    (.completed t.completedTree hN hF hA)
  refine ⟨_, _, ⟨t.completedTree⟩, ?_, ?_, _, _, had, ?_, ?_⟩
  · simp [Section3.Judgement.currentPredicates, u]
  · simp [Section3.Judgement.currentPredicates, q]
  · exact (Section3.TransitionForm.normalize_currentPredicates _ hF.normalizes u).2
      (by simp [Section3.Judgement.currentPredicates])
  · exact (Section3.TransitionForm.normalize_currentPredicates _ hF.normalizes q).2
      (by simp [Section3.Judgement.currentPredicates])
end

#print axioms unrestricted_tree_both

end STLTableau.Section4.RawFiniteness.Unrestricted
