/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Derivation.Branches.RawBranchCurrentShape
import STLTableaux.Closure.Expansion.RawRankReplay

/-! Lemmas 4.19–4.20 for exact syntactic labels of the raw schema family.
The proof instantiates fresh opening/check schemas; existing states are
never alpha-converted, and predicates are compared by ordinary equality. -/
namespace STLTableau.Section3.ConcreteMixed
open BranchwiseExpansion
open STLTableau.Section4.Finiteness
open ConcreteContextual (openingForm openingForm_resets openingForm_next)
variable {Clock Var : Type*} [DecidableEq Clock]

noncomputable def literalLevelRank (F : TransitionForm Clock Var) (i : ℕ) : ℕ :=
  rank catalogue.BranchwisePExpansion literalCurrent Predicate.complexity F i

private def unboundBody (F : TransitionForm Clock Var) : Set Clock :=
  F.bodyFreeClocks \ F.current.resets.clocks

private theorem branchwise_unboundBody_eq {p : Predicate Clock Var}
    {F G : TransitionForm Clock Var} (hp : p ∈ literalCurrent F)
    (hs : catalogue.BranchwisePExpansion p F G) : unboundBody G = unboundBody F := by
  apply Set.Subset.antisymm ?_ hs.extension.unboundBody_mono
  rcases hs.eq_union_or_identity with ⟨_, rfl⟩ | ⟨B, hb, _, rfl⟩
  · exact Set.Subset.rfl
  · intro c hc
    rcases TransitionForm.unboundBody_union_subset F B hc with hf | hb'
    · exact hf
    · have hcp := RawClosure.branch_free_subset hb (Or.inr hb')
      exact ⟨Or.inl ⟨.predicate p, hp, hcp.1⟩, hcp.2⟩

private theorem branchwise_current_reset {p : Predicate Clock Var}
    {F G : TransitionForm Clock Var} (hs : catalogue.BranchwisePExpansion p F G)
    {c : Clock} {a : NNReal} (hc : G.current.resets.value c = some a) :
    F.current.resets.value c = some a ∨ a = 0 := by
  rcases hs.eq_union_or_identity with ⟨_, rfl⟩ | ⟨B, hB, _, rfl⟩
  · exact Or.inl hc
  obtain ⟨J, A, raw, hn, rfl⟩ := branch_raw_factor hB
  change (F.current.resets.union (A.current.resets.union F.current.resets)).value c =
    some a at hc
  cases hf : F.current.resets.value c with
  | none =>
    cases hA : A.current.resets.value c with
    | none => simp only [ClockResetSet.union, hf, hA, reduceCtorEq] at hc
    | some b =>
      have hab : b = a := by
        simpa only [ClockResetSet.union, hf, hA, Option.some.injEq] using hc
      have hb := RawClosure.raw_catalogue_branch raw hn ClockResetSet.empty
      rw [ConcreteContextual.underReset_empty_branchwise] at hb
      exact Or.inr (hab.symm.trans (ConcreteContextual.mixed_current_reset_zero hb hA))
  | some b => exact Or.inl (by simpa only [ClockResetSet.union, hf] using hc)

private theorem literal_level_clock_data {F G : TransitionForm Clock Var} {i : ℕ}
    (hm : G ∈ literalExpansionLevel F i) :
    unboundBody G = unboundBody F ∧
      ResetIncluded F.current.resets G.current.resets ∧
      ∀ c a, G.current.resets.value c = some a →
        F.current.resets.value c = some a ∨ a = 0 := by
  induction i generalizing G with
  | zero =>
    have he : G = F := hm
    subst G
    exact ⟨rfl, fun _ _ h => h, fun _ _ h => Or.inl h⟩
  | succ i ih =>
    obtain ⟨H, hH, p, hp, hs⟩ := hm
    obtain ⟨hfree, hinc, hres⟩ := ih hH
    refine ⟨(branchwise_unboundBody_eq hp hs).trans hfree,
      fun c a hc => hs.extension.current.resets c a (hinc c a hc), ?_⟩
    intro c a hc
    rcases branchwise_current_reset hs hc with hH | hz
    · exact hres c a hH
    · exact Or.inr hz

private theorem opening_compatible (F : TransitionForm Clock Var)
    (c : Clock) (m : Marker) (k : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (hc : c ∉ unboundBody F)
    (hz : ∀ a, F.current.resets.value c = some a → a = 0) :
    F.UnionCompatible ((openingForm c m k I φ).underReset F.current.resets) := by
  let B := (openingForm c m k I φ).underReset F.current.resets
  have hr : B.current.resets =
      (ClockResetSet.singleton c 0).union F.current.resets := by
    change (openingForm c m k I φ).current.resets.union _ = _
    rw [openingForm_resets]
  have hn : B.nextPart = none := openingForm_next c m k I φ
  apply TransitionForm.unionCompatible_of_captureFree F B
  · intro d a b hda hdb
    rw [hr] at hdb
    by_cases hdc : d = c
    · subst d
      have hb : b = 0 := by
        simpa only [ClockResetSet.union, ClockResetSet.singleton, ↓reduceIte,
          Option.some.injEq] using hdb.symm
      exact (hz a hda).trans hb.symm
    · have hb : F.current.resets.value d = some b := by
        simpa only [ClockResetSet.union, ClockResetSet.singleton, hdc, ↓reduceIte] using hdb
      exact Option.some.inj (hda.symm.trans hb)
  · rw [hr, ClockResetSet.clocks_union, ClockResetSet.clocks_singleton]
    apply Set.disjoint_left.2
    rintro d (hd | hd) hdF
    · have he : d = c := hd
      exact hc (he ▸ hdF)
    · exact hdF.2 hd
  · rw [hr, ClockResetSet.clocks_union]
    exact Set.disjoint_left.2 (fun _ h hfree => hfree.2 (Or.inr h))
  all_goals intro N M hN hM; rw [hn] at hM; cases hM

/-- The only possible name obstruction to a literal opening is a
conflicting current assignment or a free occurrence it would capture. -/
private theorem opening_available_from_data
    {F H S : TransitionForm Clock Var}
    (hfH : unboundBody H = unboundBody F)
    (hincH : ResetIncluded F.current.resets H.current.resets)
    (hfS : unboundBody S = unboundBody F)
    (hresS : ∀ c a, S.current.resets.value c = some a →
      F.current.resets.value c = some a ∨ a = 0)
    {c : Clock} {m : Marker} {k : TemporalKind} {I : TimeInterval} {φ : Formula Var}
    {G : TransitionForm Clock Var}
    (hHG : SyntacticallySubsumed H G)
    (hBG : SyntacticallySubsumed ((openingForm c m k I φ).underReset H.current.resets) G) :
    S.UnionCompatible ((openingForm c m k I φ).underReset S.current.resets) := by
  have hcB : ((openingForm c m k I φ).underReset H.current.resets).current.resets.value c =
      some 0 := by
    change ((openingForm c m k I φ).current.resets.union H.current.resets).value c = _
    rw [openingForm_resets]
    simp [ClockResetSet.union, ClockResetSet.singleton]
  have hcG := hBG.current.resets c 0 hcB
  have hcH : c ∉ unboundBody H :=
    fun hc => Set.disjoint_left.1 hHG.outerFresh ⟨0, hcG⟩ hc
  have hcS : c ∉ unboundBody S := by rwa [hfS, ← hfH]
  refine opening_compatible S c m k I φ hcS ?_
  intro a hSa
  rcases hresS c a hSa with hFa | hz
  · exact Option.some.inj ((hHG.current.resets c a (hincH c a hFa)).symm.trans hcG)
  · exact hz


private theorem literal_level_append {F S T : TransitionForm Clock Var} {i j : ℕ}
    (hS : S ∈ literalExpansionLevel F i) (hT : T ∈ literalExpansionLevel S j) :
    T ∈ literalExpansionLevel F (i + j) := by
  induction j generalizing T with
  | zero => have he : T = S := hT; subst T; exact hS
  | succ j ih =>
    obtain ⟨H, hH, p, hp, hs⟩ := hT
    exact ⟨H, ih hH, p, hp, hs⟩

/-- Replay is about the exact output label. An upper source may be obtained
by a different fresh schema instance with the same body, not by renaming the
state that witnessed its earlier occurrence. -/
private theorem replay_child [Infinite Clock] {F H G : TransitionForm Clock Var}
    {n i : ℕ} {p q : Predicate Clock Var}
    (hH : H ∈ literalExpansionLevel F n)
    (hs : catalogue.BranchwisePExpansion p H G)
    (hp : p ∈ literalLabels F i)
    (hq : q ∈ literalCurrent G) (hnew : q ∉ literalCurrent H) :
    q ∈ literalLabels F (i+1) := by
  by_cases hp0 : p ∈ literalCurrent F
  · exact replay_initial_child hH hp0 hs hq hnew i
  obtain ⟨S, hS, hpS⟩ := hp
  obtain ⟨B, hb, hBG, hqB⟩ := hs.new_current_witness hq hnew
  cases q with
  | bounded c d m m' k I φ =>
    obtain ⟨J, R, raw, hn, rfl⟩ := branch_raw_factor hb
    exact (raw.no_current_bounded c d m m' k I φ
      ((TransitionForm.normalize_currentPredicates J hn _).1 hqB)).elim
  | upper c m k I φ =>
    obtain ⟨rfl, rfl⟩ := branch_upper_literal hb hqB
    obtain ⟨hfH, hincH, _⟩ := literal_level_clock_data hH
    obtain ⟨hfS, _, hresS⟩ := literal_level_clock_data hS
    have hcon := opening_available_from_data hfH hincH hfS hresS hs.extension hBG
    have hstep := ClosureCatalogue.BranchwisePExpansion.of_compatible_union
      (ConcreteContextual.mixed_opening_branch c m k I φ S.current.resets) hcon
    exact ⟨_, ⟨S, hS, _, hpS, hstep⟩,
      hcon.right.current.locals ((ConcreteContextual.openingForm_current_mem
        c m k I φ _).2 rfl)⟩
  | plain φ =>
    cases p with
    | plain θ =>
      obtain ⟨T, hT, hqT⟩ := replay_plain_source hb hqB S
      exact ⟨T, ⟨S, hS, _, hpS, hT⟩, hqT⟩
    | bounded c d m m' k I θ =>
      have initial : Local.predicate (.bounded c d m m' k I θ) ∈ F.current.locals := by
        have inv : ∀ j (T : TransitionForm Clock Var), T ∈ literalExpansionLevel F j →
            Local.predicate (.bounded c d m m' k I θ) ∈ T.current.locals →
            Local.predicate (.bounded c d m m' k I θ) ∈ F.current.locals := by
          intro j
          induction j with
          | zero => intro T hT hpT; have he : T = F := hT; subst T; exact hpT
          | succ j ih =>
            intro T hT hpT
            obtain ⟨A, hA, r, hr, he⟩ := hT
            by_cases hpA : Local.predicate (.bounded c d m m' k I θ) ∈ A.current.locals
            · exact ih A hA hpA
            · obtain ⟨C, hc, _, hpC⟩ := he.new_current_witness hpT hpA
              obtain ⟨J, R, raw, hn, rfl⟩ := branch_raw_factor hc
              exact (raw.no_current_bounded c d m m' k I θ
                ((TransitionForm.normalize_currentPredicates J hn _).1 hpC)).elim
        exact inv i S hS hpS
      exact (hp0 initial).elim
    | upper c m k I θ =>
      obtain ⟨J, R, raw, hn, rfl⟩ := branch_raw_factor hb
      have he := raw.upper_plain_body rfl
        ((TransitionForm.normalize_currentPredicates J hn _).1 hqB)
      subst φ
      cases i with
      | zero => exact (hp0 ((show S = F from hS) ▸ hpS)).elim
      | succ i =>
        obtain ⟨A, hA, hpA⟩ := literal_upper_source_before hS hpS hp0
        obtain ⟨T, hT, hqT⟩ := fresh_temporal_body A m k I θ hpA
        exact ⟨T, by simpa only [Nat.add_assoc] using
          (literal_level_append (i := i) (j := 2) hA hT), hqT⟩

/-- Raw rule-schema first-appearance provenance on exact syntactic labels. -/
theorem literal_freshProvenance [Infinite Clock] (F : TransitionForm Clock Var) :
    FreshProvenance catalogue.BranchwisePExpansion literalCurrent Predicate.complexity F := by
  intro i q hq
  obtain ⟨hnext, hold⟩ := mem_fresh_succ.mp hq
  obtain ⟨G, hG, hqG⟩ := mem_labels.mp hnext
  obtain ⟨H, hH, p, hp, hs⟩ := mem_level_succ.mp hG
  have hqH : q ∉ literalCurrent H := fun h => hold ⟨H, hH, h⟩
  have hpL : p ∈ literalLabels F i := ⟨H, hH, hp⟩
  refine ⟨p, ?_, hs.new_current_complexity hqG hqH⟩
  cases i with
  | zero => exact hpL
  | succ i => exact ⟨hpL, fun hpOld => hold (replay_child hH hs hpOld hqG hqH)⟩

omit [DecidableEq Clock] in
private theorem initial_bounded (F : TransitionForm Clock Var) :
    ∃ N, ∀ p ∈ literalCurrent F, Predicate.complexity p ≤ N := by
  have hf : (literalCurrent F).Finite := by
    have hi : Function.Injective (Local.predicate : Predicate Clock Var → Local Clock Var) :=
      fun _ _ h => Local.predicate.inj h
    exact F.current.locals_finite.preimage hi.injOn
  exact (hf.image Predicate.complexity).bddAbove.imp (fun _ h _ hp => h ⟨_, hp, rfl⟩)


/-- Lemma 4.19 for the original raw schema family and syntactic equality. -/
theorem literal_rank_decrease [Infinite Clock] (F : TransitionForm Clock Var)
    (i : ℕ) (hi : 0 < literalLevelRank F i) :
    literalLevelRank F (i+1) < literalLevelRank F i := by
  obtain ⟨N, hN⟩ := initial_bounded F
  exact rank_succ_lt_of_pos (literal_freshProvenance F) hN hi

/-- Lemma 4.20 for the raw family: positive-complexity first appearances
vanish eventually. This is distinct from rule-closure of each state. -/
theorem literal_rank_eventually_zero [Infinite Clock] (F : TransitionForm Clock Var) :
    ∃ k : ℕ, ∀ i ≥ k, literalLevelRank F i = 0 := by
  obtain ⟨N, hN⟩ := initial_bounded F
  exact rank_eventually_zero (literal_freshProvenance F) hN

/-- Rank zero bounds only the fresh frontier, not all predicates retained in
an individual transition. In particular it excludes fresh interval predicates. -/
theorem literal_fresh_complexity_zero [Infinite Clock]
    {F : TransitionForm Clock Var} {i : ℕ} (hz : literalLevelRank F i = 0)
    {p : Predicate Clock Var}
    (hp : p ∈ fresh catalogue.BranchwisePExpansion literalCurrent F i) :
    p.complexity = 0 := by
  obtain ⟨N, hN⟩ := initial_bounded F
  have hb := complexity_le_rank (fresh_bounded (literal_freshProvenance F) hN i) hp
  change p.complexity ≤ literalLevelRank F i at hb
  omega

/-- At a zero-rank level, every positive-complexity predicate (in particular
every upper/two-clock predicate) was already in the preceding pool. -/
theorem literal_positive_mem_previous_of_rank_zero [Infinite Clock]
    {F : TransitionForm Clock Var} {i : ℕ} (hz : literalLevelRank F (i + 1) = 0)
    {p : Predicate Clock Var} (hp : p ∈ literalLabels F (i + 1))
    (hpos : 0 < p.complexity) : p ∈ literalLabels F i := by
  by_contra hn
  have := literal_fresh_complexity_zero hz (show p ∈ fresh
    catalogue.BranchwisePExpansion literalCurrent F (i + 1) from ⟨hp, hn⟩)
  omega

/-- The first zero exists, with positive ranks strictly before it. -/
theorem literal_first_rank_zero [Infinite Clock] (F : TransitionForm Clock Var) :
    ∃ k, literalLevelRank F k = 0 ∧ ∀ i < k, 0 < literalLevelRank F i := by
  classical
  obtain ⟨k, hk⟩ := literal_rank_eventually_zero F
  have hex : ∃ i, literalLevelRank F i = 0 := ⟨k, hk k le_rfl⟩
  exact ⟨Nat.find hex, Nat.find_spec hex,
    fun i hi => Nat.pos_of_ne_zero (Nat.find_min hex hi)⟩

/-- Once the first-appearance rank is zero, every later literal label is
already in that level's pool. Neither the pool nor its levels need be finite. -/
theorem literal_labels_subset_of_rank_zero [Infinite Clock]
    {F : TransitionForm Clock Var} {k : ℕ} (hz : literalLevelRank F k = 0) :
    ∀ j, literalLabels F (k + j) ⊆ literalLabels F k := by
  obtain ⟨N, hN⟩ := initial_bounded F
  have step : ∀ i, literalLevelRank F i = 0 →
      literalLabels F (i + 1) ⊆ literalLabels F i := by
    intro i hi p hp
    by_contra hn
    have he := fresh_succ_eq_empty_of_rank_zero (literal_freshProvenance F) hN hi
    exact Set.notMem_empty p (he ▸ (show p ∈ fresh catalogue.BranchwisePExpansion
      literalCurrent F (i + 1) from ⟨hp, hn⟩))
  have hzall : ∀ j, literalLevelRank F (k + j) = 0 := by
    intro j
    induction j with
    | zero => exact hz
    | succ j ih => exact rank_succ_zero_of_zero (literal_freshProvenance F) hN ih
  intro j
  induction j with
  | zero => exact Set.Subset.rfl
  | succ j ih => exact (step (k + j) (hzall j)).trans ih

/-- Finite rank does not imply finite syntactic levels. With an infinite
ambient alphabet, a clock-free temporal source admits infinitely many
literal upper labels already at level one. -/
theorem literal_first_level_infinite [Infinite Clock] (F : TransitionForm Clock Var)
    (hF : F.allClocks = ∅) (m : Marker) (k : TemporalKind) (I : TimeInterval)
    (φ : Formula Var)
    (hp : Local.predicate (.plain (timedFormula k I φ)) ∈ F.current.locals) :
    (literalLabels F 1).Infinite := by
  let f : Clock → Predicate Clock Var := fun c => .upper c m k I φ
  have hinj : Function.Injective f := by intro c d he; exact Predicate.upper.inj he |>.1
  apply (Set.infinite_range_of_injective hinj).mono
  rintro q ⟨c, rfl⟩
  obtain ⟨T, ht, hq, _⟩ := fresh_opening_at F c (by simp [hF]) m k I φ
  exact ⟨T, ⟨F, rfl, _, hp, ht⟩, hq⟩

end STLTableau.Section3.ConcreteMixed
