/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Derivation.Branches.RawBranchSupport
import STLTableaux.Finiteness.Derivation.Branches.RawBranchPrivacy
import STLTableaux.Finiteness.Derivation.Branches.RawBranchCanonical
import STLTableaux.Finiteness.Derivation.CanonicalResetMap
import STLTableaux.Finiteness.Derivation.NormalizationSupport
import STLTableaux.Closure.Expansion.BranchwisePotential

/-! Clock separation for the literal rule-schema construction. No clock
permutation or alpha representative is selected in this construction. -/
namespace STLTableau.Section3.RawClosure
open STLTableau.Section4.Finiteness
variable {Clock Var : Type*}

def clocks (p : Predicate Clock Var) : Set Clock := Judgement.freeClocks (.predicate p)

def separated (S : StateForm Clock Var) : Prop :=
  ∀ p q, Local.predicate p ∈ S.locals → Local.predicate q ∈ S.locals → p ≠ q →
    Disjoint (clocks p) (clocks q)

def stateSupport (S : StateForm Clock Var) : Set Clock :=
  S.guardClocks ∪ S.localClocks ∪ S.resets.clocks

def nextSupport (F : TransitionForm Clock Var) : Set Clock :=
  match F.nextPart with | none => ∅ | some N => stateSupport N

def nextSeparated (F : TransitionForm Clock Var) : Prop :=
  ∀ N, F.nextPart = some N → separated N

set_option maxHeartbeats 8000000 in
-- The exhaustive finite/unbounded branch normalization exceeds the default budget.
set_option linter.unusedSimpArgs false in
/-- All current children of an actual raw branch are private, its next state
is private, and its current children do not use even a guard/reset name of
its own future part. This is checked on every actual rule branch. -/
theorem raw_layout [DecidableEq Clock] {p : Predicate Clock Var}
    {B : MixedJ Clock Var} (raw : RawBranch p B)
    {G : TransitionForm Clock Var} (hn : TransitionForm.normalize? B = some G) :
    separated G.current ∧ nextSeparated G ∧ Disjoint G.current.localClocks (nextSupport G) := by
  cases raw with
  | finite hr hb =>
    (cases hr <;>
      simp only [ExpansionRule.plainAnd, ExpansionRule.plainOr, ExpansionRule.plainUntil,
        ExpansionRule.plainRelease, ExpansionRule.openEventually, ExpansionRule.openAlways,
        ExpansionRule.upperAlways, ExpansionRule.boundedAlways, ExpansionRule.upperEventually,
        ExpansionRule.boundedEventually, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_append] at hb <;>
      (try split_ifs at hb) <;>
      (try simp only [List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hb) <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals
      simp only [ExpansionRule.upperAlways_defer, ExpansionRule.upperAlways_check,
        ExpansionRule.boundedAlways_defer, ExpansionRule.boundedAlways_check,
        ExpansionRule.boundedAlways_finish, ExpansionRule.upperEventually_defer,
        ExpansionRule.upperEventually_check, ExpansionRule.boundedEventually_defer,
        ExpansionRule.boundedEventually_check, ExpansionRule.boundedEventually_finish,
        STLTableau.Judgement.markedLT_eq_clock, STLTableau.Judgement.markedGT_eq_clock,
        Judgement.ofFinite, TransitionForm.normalize?, Option.bind_some, Option.map_some,
        TransitionForm.unionNext, TransitionForm.ofState, TransitionForm.ofNextState,
        TransitionForm.union, TransitionForm.underReset] at hn
      cases hn
      simp [separated, clocks, nextSeparated, nextSupport, stateSupport,
        StateForm.localClocks, StateForm.guardClocks, StateForm.ofLocal, StateForm.ofGuard,
        StateForm.empty, StateForm.union, TransitionForm.underReset,
        Local.freeClocks, Local.toJudgement,
        Judgement.freeClocks, Predicate.ofFinite]
    all_goals aesop (add simp Judgement.freeClocks)
  | infinite hr hb =>
    (cases hr <;>
      simp only [UnboundedClocked.upperAlwaysBranches, UnboundedClocked.boundedAlwaysBranches,
        UnboundedClocked.upperEventuallyBranches, UnboundedClocked.boundedEventuallyBranches,
        List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at hb <;>
      (try split_ifs at hb) <;>
      (try simp only [List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hb) <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals
      simp only [UnboundedClocked.upperAlwaysDefer, UnboundedClocked.upperAlwaysCheck,
        UnboundedClocked.boundedAlwaysDefer, UnboundedClocked.boundedAlwaysCheck,
        UnboundedClocked.upperEventuallyDefer, UnboundedClocked.upperEventuallyCheck,
        UnboundedClocked.boundedEventuallyDefer, UnboundedClocked.boundedEventuallyCheck,
        UnboundedClocked.boundedEventuallyFinish, UnboundedClocked.alwaysWait,
        UnboundedClocked.alwaysLast, UnboundedClocked.Node.lt, UnboundedClocked.Node.gt,
        Judgement.ofUnbounded, TransitionForm.normalize?, Option.bind_some, Option.map_some,
        TransitionForm.unionNext, TransitionForm.ofState, TransitionForm.ofNextState,
        TransitionForm.union, TransitionForm.underReset] at hn
      cases hn
      simp [separated, clocks, nextSeparated, nextSupport, stateSupport,
        StateForm.localClocks, StateForm.guardClocks, StateForm.ofLocal, StateForm.ofGuard,
        StateForm.empty, StateForm.union, TransitionForm.underReset,
        Local.freeClocks, Local.toJudgement,
        Judgement.freeClocks, Predicate.ofUnbounded]
  | opening c m kind a φ =>
    simp only [UnboundedClocked.opening, Judgement.ofUnbounded, TransitionForm.normalize?,
      Option.bind_some, Option.map_some, TransitionForm.unionNext, TransitionForm.ofState,
      TransitionForm.union, TransitionForm.underReset] at hn
    cases hn
    simp [separated, clocks, nextSeparated, nextSupport, StateForm.localClocks,
      StateForm.ofLocal, StateForm.union, TransitionForm.underReset,
      Local.freeClocks, Local.toJudgement,
      Judgement.freeClocks, Predicate.ofUnbounded]



@[simp] theorem syntax_predicate_clocks (p : Predicate Clock Var) :
    syntaxClocks (.predicate p) = clocks p := by cases p <;> rfl

theorem support_flat (F : TransitionForm Clock Var) :
    F.allClocks = stateSupport F.current ∪ nextSupport F := by
  ext c
  cases hn : F.nextPart <;>
    simp only [TransitionForm.allClocks, TransitionForm.freeClocks,
      TransitionForm.bodyFreeClocks, TransitionForm.boundClocks, StateForm.freeClocks,
      stateSupport, nextSupport, hn, Set.mem_union, Set.mem_sdiff,
      Set.mem_empty_iff_false] <;> tauto

theorem stateSupport_union (S T : StateForm Clock Var) :
    stateSupport (S.union T) = stateSupport S ∪ stateSupport T := by
  ext c
  simp only [stateSupport, StateForm.union, StateForm.guardClocks, StateForm.localClocks,
    ClockResetSet.clocks_union, Set.mem_union, Set.mem_setOf_eq]
  aesop

theorem nextSupport_union (F G : TransitionForm Clock Var) :
    nextSupport (F.union G) = nextSupport F ∪ nextSupport G := by
  cases hf : F.nextPart <;> cases hg : G.nextPart <;>
    simp [nextSupport, TransitionForm.union, TransitionForm.unionNext, hf, hg,
      stateSupport_union]

@[simp] theorem nextSupport_underReset (F : TransitionForm Clock Var)
    (R : ClockResetSet Clock) : nextSupport (F.underReset R) = nextSupport F := rfl

theorem local_predicate_support {S : StateForm Clock Var} {p : Predicate Clock Var}
    (hp : Local.predicate p ∈ S.locals) : clocks p ⊆ S.localClocks :=
  fun _ hc => ⟨.predicate p, hp, hc⟩

theorem current_subset_all (F : TransitionForm Clock Var) :
    stateSupport F.current ⊆ F.allClocks := by rw [support_flat]; exact Set.subset_union_left

theorem next_subset_all (F : TransitionForm Clock Var) : nextSupport F ⊆ F.allClocks := by
  rw [support_flat]; exact Set.subset_union_right

theorem separated_mono {S T : StateForm Clock Var} (h : S.locals ⊆ T.locals)
    (ht : separated T) : separated S := fun p q hp hq hne => ht p q (h hp) (h hq) hne

theorem separated_union {S T : StateForm Clock Var}
    (hs : separated S) (ht : separated T) (hd : Disjoint S.localClocks T.localClocks) :
    separated (S.union T) := by
  intro p q hp hq hne
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact hs p q hp hq hne
  · exact hd.mono (local_predicate_support hp) (local_predicate_support hq)
  · exact hd.symm.mono (local_predicate_support hp) (local_predicate_support hq)
  · exact ht p q hp hq hne

theorem ready_mono {F G : TransitionForm Clock Var} (h : SyntacticallySubsumed F G)
    (hg : G.Ready) : F.Ready := by
  refine ⟨fun l hl => hg.1 l (h.current.locals hl), ?_⟩
  intro N hn
  obtain ⟨M, hm, hNM, _⟩ := h.next N hn
  exact fun l hl => hg.2 M hm l (hNM.locals hl)

theorem nextSeparated_mono {F G : TransitionForm Clock Var}
    (h : SyntacticallySubsumed F G) (hg : nextSeparated G) : nextSeparated F := by
  intro N hn
  obtain ⟨M, hm, hNM, _⟩ := h.next N hn
  exact separated_mono hNM.locals (hg M hm)

variable [DecidableEq Clock]

/-- The active construction invariant. Readiness includes distinct endpoint
clocks inside each two-clock predicate. `pending` covers next guards and
reset names, as well as next predicate occurrences. -/
structure Good (F : TransitionForm Clock Var) : Prop where
  ready : F.Ready
  current : separated F.current
  next : nextSeparated F
  pending : ∀ p, Local.predicate p ∈ F.current.locals →
    ¬ ConcreteMixed.catalogue.RuleClosedFor F p → Disjoint (clocks p) (nextSupport F)

/-- A generator needs only internal clock separation; its next part is empty. -/
theorem good_ofState (S : StateForm Clock Var) (hr : S.Ready) (hs : separated S) :
    Good (TransitionForm.ofState S) := by
  refine ⟨⟨hr, ?_⟩, hs, ?_, ?_⟩
  · intro N hn; cases hn
  · intro N hn; cases hn
  · intro p hp ho
    exact Set.disjoint_empty _

/-- Raw current reset names are newly introduced; source clocks, including
both endpoint names, are never current-reset binders of the selected branch. -/
theorem raw_current_resets {p : Predicate Clock Var} {B : MixedJ Clock Var}
    (raw : RawBranch p B) {G : TransitionForm Clock Var} (hg : SafeNormalization B G)
    (x : Clock) (hb : resetNames B ⊆ clocks p ∪ {x}) : G.current.resets.clocks ⊆ {x} := by
  obtain ⟨R, L, Ns, C, _, _, _, _, _, _, _, hd, hsub, hmap⟩ :=
    raw.canonical_with_exact_reset_map
  rw [safe_reset_map hg, ← hmap]
  intro c hc
  rcases hb (hsub hc) with hp | hx
  · exact False.elim (Set.disjoint_left.1 hd hc (by simpa only [syntax_predicate_clocks] using hp))
  · exact hx

/-- The literal raw rule instance, under the unchanged ambient reset. -/
theorem raw_catalogue_branch {p : Predicate Clock Var} {B : MixedJ Clock Var}
    (raw : RawBranch p B) {G : TransitionForm Clock Var}
    (hn : TransitionForm.normalize? B = some G) (R : ClockResetSet Clock) :
    ConcreteMixed.catalogue.Branch p R (G.underReset R) := by
  cases raw with
  | finite hr hm => exact Or.inl ⟨_, _, _, G, rfl, hr, hm, hn, rfl⟩
  | infinite hr hm => exact Or.inr (Or.inl ⟨_, _, _, G, rfl, hr, hm, hn, rfl⟩)
  | opening c m kind a φ => exact Or.inr (Or.inr ⟨c, m, kind, a, φ, G, rfl, hn, rfl⟩)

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

end STLTableau.Section3.RawClosure
