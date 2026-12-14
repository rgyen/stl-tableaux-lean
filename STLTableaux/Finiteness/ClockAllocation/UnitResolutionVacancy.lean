/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.ClockAllocation.AlternatingAllocation

/-! At resolution one, exclude a guard-only predecessor whenever a new
opening is needed. The argument uses the actual selected ledger. -/
namespace STLTableau.Section4.SharedSpare.UnitCase
open Finiteness Section3
open TruthPartitionIntervals InputOrigins
open scoped STL
local notation "StateForm" => Section3.StateForm
local notation "TransitionForm" => Section3.TransitionForm
noncomputable section
variable {Clock Var : Type*} [DecidableEq Clock]
variable {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    {N M : StateForm Clock Var} {J H Er : MixedJ Clock Var} {W : Set Clock}
    {owned : OwnedPending J N.resets W} {F : TransitionForm Clock Var}
    {O : InputOrigins σ P α k N} {T : SelectedTree O.eligible O.strictClocks owned H Er}
    {root : Formula Var} {u : Sig root}
variable [Infinite Clock] {v inc : Equiv.Perm Clock}
    {f : SlotFrame (virtual root) N v} {a : Sig root → RootSlot root}
variable (hb : ∀ e ∈ T.rawLedger, e.source.formula ≼ root)
    (hi : SafeNormalization J (.ofState N)) (hl : ∀ l, l ∈ owned.locals ↔ l ∈ N.locals)
    (ha : ∀ u, (a u).1 = u) (hf : ∀ u, a u ∉ SlotFrame.occupied f.role)
    (facts : SelectedOutputFacts owned ∅ O.strictClocks σ P α k H Er F)

/- The classification covers all finite and unbounded clocked branches
with a next clock. A guard-only, nonterminal finish has a bounded
source and requires the operand on the current piece. -/

def Out (B : MixedJ Clock Var) (t : TemporalKind) (I : TimeInterval) (φ : Formula Var) :=
  (∃ K ∈ nextPayloads B, Local.terminal ∈ currentLocalSet K) ∨
  (∃ K ∈ nextPayloads B, ∃ c d m b, Local.predicate (.bounded c d m b t I φ) ∈ currentLocalSet K)

def Shape (p : Predicate Clock Var) (B : MixedJ Clock Var) :=
  match p with
  | .plain _ => True
  | .upper _ _ t I φ => Out B t I φ
  | .bounded _ _ _ _ t I φ => Out B t I φ ∨
      (Predicate.plain φ ∈ B.currentPredicates ∧
        (t = TemporalKind.eventually ∨ ∃ i, I = TimeInterval.bounded i))

set_option maxHeartbeats 12000000 in
-- Normalize all marker cases of the finite and unbounded branch lists.
set_option linter.unusedSimpArgs false in
omit [Infinite Clock] in
theorem classify {p : Predicate Clock Var} {B : MixedJ Clock Var} (h : RawBranch p B)
    {x : Clock} (hx : x ∈ nextSyntaxClocks B) : Shape p B := by
  cases h with
  | finite hr hb =>
    (cases hr <;>
      simp only [ExpansionRule.plainAnd,ExpansionRule.plainOr,ExpansionRule.plainUntil,
        ExpansionRule.plainRelease,ExpansionRule.openEventually,ExpansionRule.openAlways,
        ExpansionRule.upperAlways,ExpansionRule.boundedAlways,ExpansionRule.upperEventually,
        ExpansionRule.boundedEventually,List.mem_cons,List.not_mem_nil,or_false,
        List.mem_append] at hb <;>
      (try split_ifs at hb) <;>
      (try simp only [List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hb) <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals simp_all [Out, Shape, nextPayloads,currentLocalSet,nextSyntaxClocks,
      ExpansionRule.upperAlways_defer,ExpansionRule.upperAlways_check,
      ExpansionRule.boundedAlways_defer,ExpansionRule.boundedAlways_check,
      ExpansionRule.boundedAlways_finish,
      ExpansionRule.upperEventually_defer,ExpansionRule.upperEventually_check,
      ExpansionRule.boundedEventually_defer,ExpansionRule.boundedEventually_check,
      ExpansionRule.boundedEventually_finish,
      STLTableau.Judgement.markedLT_eq_clock,STLTableau.Judgement.markedGT_eq_clock,
      Section3.Judgement.ofFinite,Section3.Predicate.ofFinite,
      Section3.Judgement.currentPredicates,timedFormula]
  | infinite hr hb =>
    (cases hr <;>
      simp only [UnboundedClocked.upperAlwaysBranches,UnboundedClocked.boundedAlwaysBranches,
        UnboundedClocked.upperEventuallyBranches,UnboundedClocked.boundedEventuallyBranches,
        List.mem_cons,List.not_mem_nil,or_false,
        List.mem_append] at hb <;>
      (try split_ifs at hb) <;>
      (try simp only [List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hb) <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals simp_all [Out, Shape, nextPayloads,currentLocalSet,nextSyntaxClocks,
      UnboundedClocked.upperAlwaysDefer,UnboundedClocked.upperAlwaysCheck,
      UnboundedClocked.boundedAlwaysDefer,UnboundedClocked.boundedAlwaysCheck,
      UnboundedClocked.alwaysWait,UnboundedClocked.alwaysLast,
      UnboundedClocked.upperEventuallyDefer,UnboundedClocked.upperEventuallyCheck,
      UnboundedClocked.boundedEventuallyDefer,UnboundedClocked.boundedEventuallyCheck,
      UnboundedClocked.boundedEventuallyFinish,UnboundedClocked.Node.lt,UnboundedClocked.Node.gt,
      Section3.Judgement.ofUnbounded,Section3.Predicate.ofUnbounded,
      Section3.Judgement.currentPredicates,timedFormula]
  | opening => trivial

/- At resolution one every finite interval starts at zero. For always,
use adjacency and coverage, without deciding which piece owns a boundary.
Unbounded eventually instead uses backward monotonicity. -/

theorem lower_zero (I : BoundedTimeInterval) (h : intervalResolution (.bounded I) ≤ 1) :
    I.lower = 0 := by
  have h' := (Nat.le_ceil (I.upper / (I.upper - I.lower))).trans
    (Nat.cast_le.mpr h : (↑(intervalResolution (.bounded I)) : ℝ) ≤ (↑(1 : ℕ) : ℝ))
  rw [Nat.cast_one] at h'
  have hh := (div_le_iff₀ (sub_pos.mpr I.nonSingular)).mp h'
  linarith [I.lower_nonnegative]

theorem finish_truth {i j : Fin P.size} (hadj : j.val = i.val+1)
    {t : TemporalKind} {I : TimeInterval} {φ : Formula Var} (hr : intervalResolution I ≤ 1)
    (ht : t = .eventually ∨ ∃ a, I = .bounded a)
    (hp : PieceTrue σ P φ i) (h : PieceTrue σ P (timedFormula t I φ) j) :
    PieceTrue σ P (timedFormula t I φ) i := by
  intro x hx
  cases I with
  | unbounded a =>
    rcases ht with rfl|⟨_,he⟩
    · obtain ⟨y,hy⟩ := piece_point σ P j
      exact Alternation.signal_unbounded_eventually_backward σ a φ x y
        (point_lt_of_index_lt P (show i < j from by omega) hx hy).le (h y hy)
    cases he
  | bounded I =>
    have hz := lower_zero I hr
    cases t with
    | eventually =>
      apply (σ.satisfies_eventually_iff _ _ _).2
      refine ⟨x,?_,hp x hx⟩
      change I.lower ≤ x.val - x.val ∧ x.val - x.val ≤ I.upper
      constructor <;> linarith [I.nonSingular]
    | always =>
      apply (σ.satisfies_always_iff _ _ _).2
      intro z hzt
      change I.lower ≤ z.val - x.val ∧ z.val - x.val ≤ I.upper at hzt
      have hm : z.val ∈ σ.domain := z.property
      rw [←P.covers] at hm
      obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hm
      by_cases he : l = i
      · subst l; exact hp z hl
      have hi : i < l := lt_of_not_ge (fun hle => by
        have hlt := point_lt_of_index_lt P (lt_of_le_of_ne hle he) hl hx
        linarith)
      obtain ⟨y,hy,hyz⟩ : ∃ y : σ.Time, y.val ∈ P.interval j ∧ y.val ≤ z.val := by
        by_cases ej : j = l
        · subst l; exact ⟨z,hl,le_rfl⟩
        obtain ⟨y,hy⟩ := piece_point σ P j
        exact ⟨y,hy,(point_lt_of_index_lt P (show j < l by omega) hy hl).le⟩
      have hxy := point_lt_of_index_lt P (show i < j by omega) hx hy
      apply (σ.satisfies_always_iff (.bounded I) φ y).1 (h y hy)
      change I.lower ≤ z.val - y.val ∧ z.val - y.val ≤ I.upper
      constructor <;> linarith

/- Plain obligations introduced by the chosen branches are either retained
or consumed with a credit, including the required boundary merge. -/
omit [Infinite Clock] in
theorem plain_output {E : Set (Predicate Clock Var)} {U : Set Clock}
    {R : ClockResetSet Clock} {o : OwnedPending J R W} (S : SelectedTree E U o H Er)
    (φ : Formula Var) (h : Local.predicate (.plain φ) ∈ o.locals ∨
      ∃ e ∈ S.rawLedger, Predicate.plain φ ∈ e.body.currentPredicates)
    (hn : φ ∉ S.upperCredits) : Predicate.plain φ ∈ H.currentPredicates := by
  induction S with
  | zero o hz =>
    rcases h with h|⟨e,he,_⟩
    · exact (canonical_currentPredicates_iff o.shape _).mpr h
    cases he
  | ordinary o b tail ih =>
    rw [outside_current]
    apply Or.inr
    apply ih
    · rcases h with h|⟨e,he,hp⟩
      · have ne : b.p ≠ .plain φ := by
          intro eq
          simp [SelectedTree.upperCredits,eq] at hn
        rw [b.split] at h
        exact Or.inl ((ordinary_child_current o b _).mpr
          (Or.inr (by simpa [Ne.symm ne] using h)))
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inl ((ordinary_child_current o b _).mpr (.inl hp))
      exact Or.inr ⟨e,he,hp⟩
    · simp only [SelectedTree.upperCredits] at hn
      intro hmem
      apply hn
      cases b.p <;> simp [hmem]
  | required o b tail ih =>
    rw [outside_current]
    simp only [SelectedTree.upperCredits,List.mem_cons,not_or] at hn
    apply ih _ hn.2
    rcases h with h|h
    · rw [b.split] at h
      have hh := b.selection.mem_iff.mp
        (show Local.predicate (.plain φ) ∈ b.left++b.right by simpa using h)
      exact Or.inl ((boundary_child_current o b _).mpr (.inr (by simpa [hn.1] using hh)))
    exact Or.inr h
  | optional o b a forced tail ih =>
    rw [outside_current,outside_current]
    simp only [SelectedTree.upperCredits,List.mem_cons,not_or] at hn
    apply Or.inr
    apply ih _ hn.2
    rcases h with h|⟨e,he,hp⟩
    · rw [b.split] at h
      have hh := b.selection.mem_iff.mp
        (show Local.predicate (.plain φ) ∈ b.left++b.right by simpa using h)
      have ht := (boundary_child_current o b (.plain φ)).mpr (.inr (by simpa using hh))
      rw [a.split] at ht
      exact Or.inl ((ordinary_child_current _ a _).mpr (.inr (by simpa [forced] using ht)))
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl ((ordinary_child_current _ a _).mpr (.inl hp))
    exact Or.inr ⟨e,he,hp⟩

include hl facts in
omit [Infinite Clock] in
theorem body_truth (hk : k.val < P.size) {φ : Formula Var}
    {e : RawLedgerEntry (Clock := Clock) (Var := Var)} (he : e ∈ T.rawLedger)
    (hp : Predicate.plain φ ∈ e.body.currentPredicates) :
    PieceTrue σ P φ ⟨k.val, hk⟩ := by
  have hout := (facts.1.holds σ P α k).1 facts.2.2.1
  have ht : Judgement.holds σ P α k (.predicate (.plain φ)) := by
    by_cases hh : φ ∈ T.upperCredits
    · exact T.upper_credit_plain_truth σ P α k (O.eligibility owned hl) hout hh
    exact current_plain_truth H φ σ P α k (plain_output T φ (.inr ⟨_,he,hp⟩) hh) hout
  simpa only [PieceTrue,Judgement.holds,dif_pos hk,Predicate.holds,
    STLTableau.predicateSatisfies] using ht

/- Restore vacancy when the next piece is true with no active pair.
Use actual next syntax to cover names that survive only in guards. -/

omit [Infinite Clock] in
theorem must_merge (O : InputOrigins σ P α k N) (hk : k.val < P.size)
    {c d : Clock} {m b : Marker} {t : TemporalKind} {I : TimeInterval} {φ : Formula Var}
    (hr : intervalResolution I ≤ 1)
    (ht : PieceTrue σ P (timedFormula t I φ) ⟨k.val, hk⟩)
    (hp : Local.predicate (.bounded c d m b t I φ) ∈ N.locals) :
    Predicate.bounded c d m b t I φ ∈ O.eligible := by
  classical
  let q : BoundedLocal N := ⟨_,hp,trivial⟩
  refine ⟨q,rfl,?_⟩
  by_contra hc
  have he : q ∈ O.endedFamily t I φ :=
    Finset.mem_filter.mpr ⟨(mem_boundedFamily _ _ _ _ _).mpr ⟨c,d,m,b,rfl⟩,hc⟩
  have hpos := Finset.card_pos.mpr ⟨q,he⟩
  have hle := O.endedFamily_card_add_one_le_resolution t I φ hk ht
  omega

def Vacant (O : InputOrigins σ P α k N) (f : SlotFrame (virtual root) N v) : Prop :=
  ∀ u : Sig root, res u ≤ 1 → Lit σ P k u → (∀ d, ¬active O u d) → (occ f u).card < res u

variable (hnil : owned.nextInputs = []) (hk : k.val < P.size) (hn : F.nextPart = some M)

include hl facts hnil hk hn in
omit [Infinite Clock] in
theorem exclude_event {x c : Clock} {e : RawLedgerEntry (Clock := Clock) (Var := Var)}
    (he : e ∈ T.rawLedger) (hx : x ∈ nextSyntaxClocks e.body)
    (hc : ClockedLeft e.source c u.val.1 u.val.2.1 u.val.2.2)
    (hr : res u ≤ 1) (ht : Lit σ P ⟨k.val + 1, by omega⟩ u)
    (hnone : ∀ d, ¬active (O.successor_origins owned T hl hnil facts hk hn) u d) : False := by
  let O' := O.successor_origins owned T hl hnil facts hk hn
  obtain ⟨hj,htrue⟩ := ht
  change k.val + 1 < P.size at hj
  have noOut : ¬Out e.body u.val.1 u.val.2.1 u.val.2.2 := by
    rintro (⟨K,hK,ht⟩ | ⟨K,hK,b,d,m,q,hq⟩)
    · have hh := facts.2.2.1.2
      simp only [hn,dif_pos hk] at hh
      have heq := hh.2 _ (T.ledger_next_local facts.1 hn he hK ht)
      simp [Local.holds,Local.toJudgement,Judgement.holds] at heq
      omega
    · exact hnone d ⟨b,m,q,must_merge O' hj hr htrue (T.ledger_next_local facts.1 hn he hK hq)⟩
  have hs := classify e.actual hx
  rcases hc with ⟨m,hm⟩ | ⟨d,m,q,hm⟩
  · rw [hm] at hs; exact noOut hs
  rw [hm] at hs
  simp only [Shape] at hs
  obtain ⟨hplain,htype⟩ := hs.resolve_left noOut
  have hφ := body_truth (O:=O) hl facts hk he hplain
  have hnow := finish_truth (i:=⟨k.val, hk⟩) (j:=⟨k.val+1,hj⟩) rfl
    (t:=u.val.1) (I:=u.val.2.1) hr htype hφ htrue
  have hp := (hl _).mp (T.bounded_ledger_origin he (by rw [hm]; trivial))
  rw [hm] at hp
  apply T.ledger_source_not_eligible he
  rw [hm]
  exact must_merge O hk hr hnow hp


include hb hi hl ha facts hnil hk hn in
theorem restore {v' : Equiv.Perm Clock} (g : SlotFrame (virtual root) M v')
    (hg : g.role = selectedNextRole root T f a M) :
    Vacant (O.successor_origins owned T hl hnil facts hk hn) g := by
  classical
  intro u hr ht hnone
  have empty : occ g u = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨ho,hfam⟩ := Finset.mem_filter.mp hs
    obtain ⟨_,x,r,hx⟩ := Finset.mem_filter.mp ho
    rw [hg] at hx
    obtain ⟨hm,role⟩ := (selectedNextRole_iff root T hi f a M x s r).mp hx
    obtain ⟨e,he,hx,hsource⟩ := T.next_clock_clocked_ledger_origin hnil facts.1 hn x hm
    have hec : ∃ c t I φ, ClockedLeft e.source c t I φ := by
      rcases hsource with ⟨c,m,t,I,φ,h⟩ | ⟨c,d,m,q,t,I,φ,h⟩
      · exact ⟨c,t,I,φ,Or.inl ⟨m,h⟩⟩
      · exact ⟨c,t,I,φ,Or.inr ⟨d,m,q,h⟩⟩
    obtain ⟨c,t,I,φ,hc⟩ := hec
    obtain ⟨w,left,hw⟩ :=
      T.ledger_clocked_left_coverage O root hb hl f a (family_of ha) e he c t I φ hc
    have hsw := T.clocked_body_role_owner hi hl e he c t I φ hc w left x
      (next_syntax_subset_body _ _ hx) s r role
    subst w
    have hsig : (t,I,φ) = (u.val.1,u.val.2.1,u.val.2.2) :=
      hw.symm.trans (Prod.ext hfam.1 (Prod.ext hfam.2.1 hfam.2.2))
    obtain ⟨rt,ri,rφ⟩ := Prod.mk.inj hsig |>.imp_right Prod.mk.inj
    subst t I φ
    exact exclude_event hl facts hnil hk hn he hx hc hr ht hnone
  rw [empty,Finset.card_empty]
  exact interval_resolution_pos _

end
end STLTableau.Section4.SharedSpare.UnitCase
