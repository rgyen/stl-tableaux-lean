/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Expansion.RawBranchwiseRank

/-! A fixed finite palette for each raw closure construction. The palette is
chosen before branch selection and existing names are preserved. This local
budget does not assert a formula-uniform bound on successive generators. -/
namespace STLTableau.Section3.RawClosure
open STLTableau.Section4.Finiteness
variable {Clock Var : Type*} [DecidableEq Clock]

/-- A step introduces at most its one selected fresh parameter. -/
theorem raw_step_support {F G : TransitionForm Clock Var} {p : Predicate Clock Var}
    (hp : Local.predicate p ∈ F.current.locals)
    {B : MixedJ Clock Var} (raw : RawBranch p B) (hg : SafeNormalization B G)
    (x : Clock) (hb : resetNames B ⊆ clocks p ∪ {x}) :
    (F.union (G.underReset F.current.resets)).allClocks ⊆ F.allClocks ∪ {x} := by
  have hG : G.allClocks ⊆ clocks p ∪ {x} := hg.allClocks_subset_syntax.trans
    (by simpa only [syntax_predicate_clocks] using
      (raw.syntaxClocks_subset_source_union_singleton x
        (by simpa only [syntax_predicate_clocks] using hb)))
  rw [NormalizationSupport.allClocks_union, NormalizationSupport.allClocks_underReset]
  refine Set.union_subset Set.subset_union_left (Set.union_subset ?_ ?_)
  · apply hG.trans
    exact Set.union_subset_union
      (fun c hc => current_subset_all F (Or.inl (Or.inr (local_predicate_support hp hc))))
      (Set.Subset.refl _)
  · exact fun c hc => Or.inl (current_subset_all F (Or.inr hc))

/-- Prescribed fresh-name branch selection, preserving the complete semantic
and separation invariant, with an explicit literal support bound. -/
theorem exists_preserving_fresh_step_at [Infinite Clock]
    (F : TransitionForm Clock Var) (good : Good F)
    (p : Predicate Clock Var) (hp : Local.predicate p ∈ F.current.locals)
    (ho : ¬ ConcreteMixed.catalogue.RuleClosedFor F p)
    (x : Clock) (hxF : x ∉ F.allClocks)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hs : F.holds σ P α k) (hi : F.EvaluatedInvariant σ P α k)
    (hst : F.UnderlyingStable σ P) :
    ∃ U, FreshStep p F U ∧ Good U ∧ U.holds σ P α k ∧
      U.EvaluatedInvariant σ P α k ∧ U.UnderlyingStable σ P ∧
      FaithfulClosure.rank ConcreteMixed.catalogue U <
        FaithfulClosure.rank ConcreteMixed.catalogue F ∧
      U.allClocks ⊆ F.allClocks ∪ {x} := by
  classical
  have hex : ∃ B, ConcreteMixed.catalogue.Branch p F.current.resets B := by
    by_contra hn
    exact ho (Or.inl hn)
  obtain ⟨C, hc⟩ := hex
  obtain ⟨J, R, hraw, hn, _⟩ := ConcreteMixed.branch_raw_factor hc
  have hna := hraw.source_nonatomic
  have hx : x ∉ syntaxClocks (.predicate p) ∪ syntaxClocks (.predicate p) := by
    intro hc
    exact hxF (current_subset_all F (Or.inl (Or.inr
      (local_predicate_support hp (by simpa only [syntax_predicate_clocks] using hc.elim id id)))))
  obtain ⟨B, raw, hfresh, hreset, htrueB, hfullB, hstable⟩ :=
    RawBranch.exists_preserving_fresh_at p (good.ready.1 _ hp) hna (.predicate p) x hx
      σ P (F.current.resets.apply α) k (hi.1 (.predicate p) hp)
      (hst p.formula (Or.inl ⟨p, hp, rfl⟩)) (hs.1.2 (.predicate p) hp)
  obtain ⟨G, hsafe, hguards⟩ := raw.safe_normalization
  have htrue := (hsafe.holds σ P (F.current.resets.apply α) k).2 htrueB
  have hfull := (raw.invariant_normalization hsafe.normalizes σ P
    (F.current.resets.apply α) k).2 hfullB
  have hb : resetNames B ⊆ clocks p ∪ {x} := by
    simpa only [syntax_predicate_clocks] using hreset
  have hu := compatible_raw_branch good hp ho raw hsafe x hxF hb
  let H := G.underReset F.current.resets
  let U := F.union H
  have hstep : FreshStep p F U :=
    ⟨x, B, G, hxF, raw, hsafe.normalizes, hb, hu, rfl⟩
  have hsH : H.holds σ P α k :=
    (TransitionForm.underReset_holds G F.current.resets hguards σ P α k).2 htrue
  have hiH : H.EvaluatedInvariant σ P α k :=
    (G.underReset_evaluatedInvariant F.current.resets σ P α k).2 hfull
  have hstH : H.UnderlyingStable σ P :=
    (TransitionForm.normalize_underlyingStable B hsafe.normalizes σ P).2 hstable
  refine ⟨U, hstep, fresh_step_good good hp ho raw hsafe x hxF hb,
    (hu.holds σ P α k).2 ⟨hs, hsH⟩,
    hu.evaluatedInvariant σ P α k hi hiH, ?_, ?_, ?_⟩
  · intro φ hφ
    rw [TransitionForm.underlyingFormulas_union] at hφ
    exact hφ.elim (hst φ) (hstH φ)
  · exact ConcreteMixed.branchwise_open_potential_decrease hp ho hstep.expansion
  · exact raw_step_support hp raw hsafe x hb

omit [DecidableEq Clock] in
/-- Syntactic restriction cannot introduce a clock name. -/
theorem subsumed_allClocks {F G : TransitionForm Clock Var}
    (h : SyntacticallySubsumed F G) : F.allClocks ⊆ G.allClocks := by
  have state {S T : StateForm Clock Var} (h : ComponentsIncluded S T) :
      stateSupport S ⊆ stateSupport T := by
    refine Set.union_subset_union (Set.union_subset_union ?_ ?_)
      (ClockResetSet.clocks_mono h.resets)
    · rintro c ⟨g, hg, he⟩; exact ⟨g, h.guards hg, he⟩
    · rintro c ⟨l, hl, hc⟩; exact ⟨l, h.locals hl, hc⟩
  rw [support_flat, support_flat]
  refine Set.union_subset_union (state h.current) ?_
  cases hn : F.nextPart with
  | none => simp [nextSupport, hn]
  | some N =>
    obtain ⟨M, hm, hi, _⟩ := h.next N hn
    simpa only [nextSupport, hn, hm] using state hi

/-- Positive remaining work reserves one unused member of the fixed pool. -/
private theorem exists_palette_fresh (Q : Finset Clock) (F : TransitionForm Clock Var)
    (hbudget : F.allClocks_finite.toFinset.card +
      FaithfulClosure.rank ConcreteMixed.catalogue F ≤ Q.card)
    {p : Predicate Clock Var} (hp : Local.predicate p ∈ F.current.locals)
    (ho : ¬ ConcreteMixed.catalogue.RuleClosedFor F p) :
    ∃ x ∈ Q, x ∉ F.allClocks := by
  classical
  have hm := (FaithfulClosure.mem_openPredicates ConcreteMixed.catalogue F p).2 ⟨hp, ho⟩
  have ht : 3 ^ p.complexity ≤ FaithfulClosure.rank ConcreteMixed.catalogue F := by
    exact Finset.single_le_sum (fun q _ => Nat.zero_le (3 ^ q.complexity)) hm
  have hpos : 0 < 3 ^ p.complexity := by positivity
  by_contra hn
  push Not at hn
  have hsub : Q ⊆ F.allClocks_finite.toFinset := by
    intro x hx
    exact (Set.Finite.mem_toFinset _).2 (hn x hx)
  have hc := Finset.card_le_card hsub
  omega

/-- Close a satisfied raw transition inside a palette fixed in advance.
One slot per unit of open-predicate potential suffices, independent of the
chosen satisfied branches. All existing names are retained literally. -/
theorem satisfied_closed_extension_within [Infinite Clock]
    (Q : Finset Clock) (F : TransitionForm Clock Var) (good : Good F)
    (hF : F.allClocks ⊆ (Q : Set Clock))
    (hbudget : F.allClocks_finite.toFinset.card +
      FaithfulClosure.rank ConcreteMixed.catalogue F ≤ Q.card)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hs : F.holds σ P α k) (hi : F.EvaluatedInvariant σ P α k)
    (hst : F.UnderlyingStable σ P) :
    ∃ H, PreservingPath σ P α k F H ∧ ConcreteMixed.catalogue.IsClosed H ∧
      Good H ∧ H.holds σ P α k ∧ H.EvaluatedInvariant σ P α k ∧
      H.UnderlyingStable σ P ∧ H.allClocks ⊆ (Q : Set Clock) := by
  classical
  have main : ∀ n (G : TransitionForm Clock Var),
      FaithfulClosure.rank ConcreteMixed.catalogue G = n → Good G →
      G.allClocks ⊆ (Q : Set Clock) →
      G.allClocks_finite.toFinset.card + n ≤ Q.card →
      G.holds σ P α k → G.EvaluatedInvariant σ P α k → G.UnderlyingStable σ P →
      ∃ H, PreservingPath σ P α k G H ∧ ConcreteMixed.catalogue.IsClosed H ∧
        Good H ∧ H.holds σ P α k ∧ H.EvaluatedInvariant σ P α k ∧
        H.UnderlyingStable σ P ∧ H.allClocks ⊆ (Q : Set Clock) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro G hn hg hsupp hbud hsat hinv hstable
      by_cases hc : ConcreteMixed.catalogue.IsClosed G
      · exact ⟨G, .nil G, hc, hg, hsat, hinv, hstable, hsupp⟩
      · have hopen := hc
        unfold ClosureCatalogue.IsClosed at hopen
        push Not at hopen
        obtain ⟨p, hp, ho⟩ := hopen
        obtain ⟨x, hxQ, hx⟩ := exists_palette_fresh Q G (by simpa [hn] using hbud) hp ho
        obtain ⟨U, hstep, hgood, hUs, hUi, hUst, hd, hsupport⟩ :=
          exists_preserving_fresh_step_at G hg p hp ho x hx σ P α k hsat hinv hstable
        have hUQ : U.allClocks ⊆ (Q : Set Clock) :=
          hsupport.trans (Set.union_subset hsupp (by simpa using hxQ))
        have hcard : U.allClocks_finite.toFinset.card ≤ G.allClocks_finite.toFinset.card + 1 := by
          have hsub : U.allClocks_finite.toFinset ⊆ insert x G.allClocks_finite.toFinset := by
            intro c hc
            have hc' := hsupport ((Set.Finite.mem_toFinset _).1 hc)
            rcases hc' with hG | hx
            · exact Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).2 hG)
            · have he : c = x := hx
              subst c
              exact Finset.mem_insert_self x _
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le x _)
        obtain ⟨H, hpath, hclosed, hH⟩ := ih _ (by omega) U rfl hgood hUQ
          (by omega) hUs hUi hUst
        exact ⟨H, .cons hp ho hstep hUs hUi hUst hpath, hclosed, hH⟩
  exact main _ F rfl good hF hbudget hs hi hst

/-- Raw minimal closure in the same preselected palette, with the actual
fresh construction, semantic invariant and literal expansion-level bound. -/
theorem satisfied_closure_within [Infinite Clock]
    (Q : Finset Clock) (F : TransitionForm Clock Var) (good : Good F)
    (hF : F.allClocks ⊆ (Q : Set Clock))
    (hbudget : F.allClocks_finite.toFinset.card +
      FaithfulClosure.rank ConcreteMixed.catalogue F ≤ Q.card)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hs : F.holds σ P α k) (hi : F.EvaluatedInvariant σ P α k)
    (hst : F.UnderlyingStable σ P) :
    ∃ U H, ConcreteMixed.catalogue.IsClosure F U ∧ Good U ∧
      U.holds σ P α k ∧ U.EvaluatedInvariant σ P α k ∧ U.UnderlyingStable σ P ∧
      U.allClocks ⊆ (Q : Set Clock) ∧
      U ∈ ConcreteMixed.literalExpansionLevel F (FaithfulClosure.rank ConcreteMixed.catalogue F) ∧
      PreservingPath σ P α k F H ∧ ConcreteMixed.catalogue.IsClosed H ∧
      H.allClocks ⊆ (Q : Set Clock) ∧ SyntacticallySubsumed U H := by
  obtain ⟨H, hpath, hcH, hgood, hsH, hiH, hstH, hHQ⟩ :=
    satisfied_closed_extension_within Q F good hF hbudget σ P α k hs hi hst
  obtain ⟨U, hcU, hUH⟩ := ConcreteMixed.catalogue.exists_minimal_closed_extension_below
    hpath.extension hcH
  have hUgood : Good U :=
    ⟨ready_mono hUH hgood.ready, separated_mono hUH.current.locals hgood.current,
      nextSeparated_mono hUH hgood.next,
      fun p hp ho => False.elim (ho (hcU.closed p hp))⟩
  exact ⟨U, H, hcU, hUgood, hUH.sound σ P α k hsH,
    hUH.evaluatedInvariant σ P α k hiH, hUH.underlyingStable σ P hstH,
    (subsumed_allClocks hUH).trans hHQ,
    ConcreteMixed.all_closures_mem_literal_level_at_potential F U hcU,
    hpath, hcH, hHQ, hUH⟩

end STLTableau.Section3.RawClosure
