/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.ClockAllocation.SharedRoleAllocation
import STLTableaux.Finiteness.Derivation.Selection.SelectedSuccessorOrigins

/-! Track a required upper expansion through the actual selected rule tree. -/
namespace STLTableau.Section4.SharedSpare
open Finiteness Section3
open TruthPartitionIntervals InputOrigins
open scoped STL
local notation "StateForm" => Section3.StateForm
local notation "TransitionForm" => Section3.TransitionForm
noncomputable section
variable {Clock Var : Type*} [DecidableEq Clock]
omit [DecidableEq Clock] in
private theorem current_atomic_of_zero (J : MixedJ Clock Var) (hz : pendingWeight J = 0)
    (p : Predicate Clock Var) (hp : p ∈ J.currentPredicates) : p.IsAtomic := by
  classical
  induction J with
  | predicate q =>
    have he : p = q := hp
    subst p
    by_contra hn
    have hh : 3 ^ q.complexity = 0 := by simpa only [pendingWeight,if_neg hn] using hz
    exact (Nat.ne_of_gt (pow_pos (by omega) _)) hh
  | conj J K ih ik =>
    change pendingWeight J + pendingWeight K = 0 at hz
    rcases hp with hp | hp
    · exact ih (Nat.add_eq_zero_iff.mp hz).1 hp
    · exact ik (Nat.add_eq_zero_iff.mp hz).2 hp
  | reset R J ih => exact ih hz hp
  | next | terminal | marker | clock => cases hp

variable {E : Set (Predicate Clock Var)} {U : Set Clock}
  {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
  {o : OwnedPending J R W} {H Er : MixedJ Clock Var}
  {c : Clock} {t : TemporalKind} {I : TimeInterval} {φ : Formula Var}
def tracks (E : Set (Predicate Clock Var)) (c : Clock) (t : TemporalKind)
    (I : TimeInterval) (φ : Formula Var) (p : Predicate Clock Var) : Prop :=
  (∃ m, p = .upper c m t I φ) ∨ (p ∈ E ∧ ∃ d m b, p = .bounded c d m b t I φ)
def need (E : Set (Predicate Clock Var)) (c : Clock) (t : TemporalKind)
    (I : TimeInterval) (φ : Formula Var) (L : List (Local Clock Var)) :=
  ∃ p, Local.predicate p ∈ L ∧ tracks E c t I φ p
def up (L : List (RawLedgerEntry (Clock := Clock) (Var := Var)))
    (c : Clock) (t : TemporalKind) (I : TimeInterval) (φ : Formula Var) :=
  ∃ e ∈ L, ∃ m, e.source = .upper c m t I φ

theorem boundary_need {b : Bool} (a : BoundaryChoice E o b) :
    need E c t I φ a.child.locals ↔ need E c t I φ o.locals := by
  constructor
  · rintro ⟨p,hp,h⟩
    rcases (boundary_child_current o a p).mp hp with rfl | ho
    · rcases h with ⟨m,he⟩ | ⟨_,_,_,_,he⟩
      · cases he
        exact ⟨_,by rw [a.split]; simp,Or.inr ⟨a.eligible,_,_,_,rfl⟩⟩
      · cases he
    · exact ⟨p,boundary_rest_subset o a ho,h⟩
  · rintro ⟨p,hp,h⟩
    rw [a.split] at hp
    by_cases he : p = .bounded a.c a.d a.m (Marker.complement a.ell) a.kind a.I a.phi
    · subst p
      rcases h with ⟨_,he⟩ | ⟨_,_,_,_,he⟩
      · cases he
      · cases he
        exact ⟨_,(boundary_child_current o a _).mpr (.inl rfl),Or.inl ⟨_,rfl⟩⟩
    have hr : Local.predicate p ∈ a.left ++ a.right := by
      simpa [he] using hp
    have hb := a.selection.mem_iff.mp hr
    have hnp : ∀ ψ, p ≠ .plain ψ := by
      rcases h with ⟨_,rfl⟩ | ⟨_,_,_,_,rfl⟩ <;> simp
    refine ⟨p,(boundary_child_current o a p).mpr (.inr ?_),h⟩
    cases b <;> simpa [hnp] using hb

theorem ordinary_need (a : OrdinaryChoice E o) (h : need E c t I φ o.locals) :
    (∃ m, a.p = .upper c m t I φ) ∨ need E c t I φ a.child.locals := by
  obtain ⟨p,hp,h⟩ := h
  by_cases he : p = a.p
  · subst p
    exact Or.inl (h.resolve_right (fun x => a.allowed.1 x.1))
  rw [a.split] at hp
  exact Or.inr ⟨p,(ordinary_child_current o a _).mpr (Or.inr (by simpa [he] using hp)),h⟩

theorem need_up (T : SelectedTree E U o H Er) (h : need E c t I φ o.locals) :
    up T.rawLedger c t I φ := by
  induction T with
  | zero o hz =>
    obtain ⟨p,hp,hp'⟩ := h
    have ha := current_atomic_of_zero _ hz p ((canonical_currentPredicates_iff o.shape p).mpr hp)
    rcases hp' with ⟨_,rfl⟩ | ⟨_,_,_,_,rfl⟩ <;> cases ha
  | ordinary o a tail ih =>
    rcases ordinary_need a h with ha|ha
    · exact ⟨_,List.mem_cons_self,ha⟩
    obtain ⟨e,he,hp⟩ := ih ha
    exact ⟨e,List.mem_cons_of_mem _ he,hp⟩
  | required o a tail ih => exact ih ((boundary_need a).mpr h)
  | optional o a u forced tail ih =>
    rcases ordinary_need u ((boundary_need a).mpr h) with ha|ha
    · exact ⟨_,List.mem_cons_self,ha⟩
    obtain ⟨e,he,hp⟩ := ih ha
    exact ⟨e,List.mem_cons_of_mem _ he,hp⟩

theorem up_need (T : SelectedTree E U o H Er)
    (h : up T.rawLedger c t I φ) :
    need E c t I φ o.locals ∨ ledgerOpeningLeft T.rawLedger c t I φ := by
  have step {J R W} {o : OwnedPending (Clock := Clock) (Var := Var) J R W}
      (a : OrdinaryChoice E o) {L} (h : need E c t I φ a.child.locals) :
      need E c t I φ o.locals ∨ ledgerOpeningLeft (⟨a.p,a.B,a.branch⟩::L) c t I φ := by
    obtain ⟨p,hp,hp'⟩ := h
    rcases (ordinary_child_current o a p).mp hp with hnew | hold
    · rcases hp' with ⟨m,rfl⟩|⟨_,d,m,b,rfl⟩
      · exact Or.inr ⟨_,List.mem_cons_self,m,(a.branch.current_upper_opening c m t I φ hnew).1,hnew⟩
      · exact False.elim (a.branch.no_current_bounded _ _ _ _ _ _ _ hnew)
    exact Or.inl ⟨p,ordinary_rest_subset o a hold,hp'⟩
  induction T with
  | zero => obtain ⟨_,he,_⟩ := h; cases he
  | required o a tail ih => exact (ih h).imp_left (boundary_need a).mp
  | ordinary o a tail ih =>
    obtain ⟨e,he,hm⟩ := h
    rcases List.mem_cons.mp he with rfl | ht
    · exact Or.inl ⟨a.p,by rw [a.split];simp,.inl hm⟩
    rcases ih ⟨e,ht,hm⟩ with hp|hp
    · exact step a hp
    exact Or.inr (hp.cons _)
  | optional o a u forced tail ih =>
    apply Or.imp_left (boundary_need a).mp
    obtain ⟨e,he,hm⟩ := h
    rcases List.mem_cons.mp he with rfl|ht
    · exact Or.inl ⟨u.p,by rw [u.split];simp,.inl hm⟩
    rcases ih ⟨e,ht,hm⟩ with hp|hp
    · exact step u hp
    exact Or.inr (hp.cons _)

end
end STLTableau.Section4.SharedSpare

/-! Parity is measured from the end of the current connected truth block. -/
namespace STLTableau.Section4.SharedSpare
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

def theta (u : Sig root) := timedFormula u.val.1 u.val.2.1 u.val.2.2
def Lit (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (k : STLTableau.Judgement.Position P)
    (u : Sig root) := ∃ h : k.val < P.size, PieceTrue σ P (theta u) ⟨k.val,h⟩
def stop (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (k : STLTableau.Judgement.Position P)
    (u : Sig root) : ℕ := by
  classical
  exact if h : Lit σ P k u then
    (truthBlockOf σ P (theta u) ⟨k.val,h.choose⟩ h.choose_spec).val.val else k.val
/-- Odd distance from this position to the end of its true block. -/
def phase (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (k : STLTableau.Judgement.Position P)
    (u : Sig root) : Prop := (stop σ P k u - k.val)%2 = 1
theorem flip {j : STLTableau.Judgement.Position P} (hj : j.val = k.val+1)
    (h : Lit σ P k u) (h' : Lit σ P j u) :
    (phase σ P j u ↔ ¬ phase σ P k u) := by
  classical
  have hc := connected_adjacent (i:=⟨k.val,h.choose⟩) (j:=⟨j.val,h'.choose⟩)
    hj h.choose_spec h'.choose_spec
  let a := truthBlockOf σ P (theta u) ⟨k.val,h.choose⟩ h.choose_spec
  let b := truthBlockOf σ P (theta u) ⟨j.val,h'.choose⟩ h'.choose_spec
  have ha : Connected (PieceTrue σ P (theta u)) ⟨k.val,h.choose⟩ a.val :=
    blockOf_connected _ _ h.choose_spec
  have hb : Connected (PieceTrue σ P (theta u)) ⟨j.val,h'.choose⟩ b.val :=
    blockOf_connected _ _ h'.choose_spec
  have he := end_unique a b (connected_trans (connected_symm ha) (connected_trans hc hb))
  have hl : j.val ≤ b.val.val := connected_le_end b _ hb
  simp only [phase,stop,dif_pos h,dif_pos h']
  change (b.val.val-j.val)%2=1 ↔ ¬ (a.val.val-k.val)%2=1
  rw [he]; omega

theorem phase_next {j : STLTableau.Judgement.Position P} (hj : j.val = k.val+1)
    (h : Lit σ P k u) (hp : phase σ P k u) : Lit σ P j u := by
  let a := truthBlockOf σ P (theta u) ⟨k.val,h.choose⟩ h.choose_spec
  have ha : Connected (PieceTrue σ P (theta u)) ⟨k.val,h.choose⟩ a.val :=
    blockOf_connected _ _ h.choose_spec
  simp only [phase,stop,dif_pos h] at hp
  change (a.val.val-k.val)%2=1 at hp
  have hb := a.val.isLt
  exact ⟨by omega,ha _ (by simp; omega) (by simp; omega)⟩

def Live (O : InputOrigins σ P α k N) (u : Sig root) (c d : Clock) :=
  ∃ m b, Predicate.bounded c d m b u.val.1 u.val.2.1 u.val.2.2 ∈ O.eligible
def Fired (T : SelectedTree O.eligible O.strictClocks owned H Er) (u : Sig root) (c : Clock) :=
  up T.rawLedger c u.val.1 u.val.2.1 u.val.2.2

theorem fired_unique (hl : ∀ l, l ∈ owned.locals ↔ l ∈ N.locals)
    {c d : Clock} (h : Fired T u c) (g : Fired T u d) : c = d := by
  classical
  obtain ⟨e,he,m,hc⟩ := h
  obtain ⟨f,hf,n,hd⟩ := g
  have heq := Finset.card_le_one.mp (T.upperFamilyEvents_card_le_one O hl u.val.1 u.val.2.1 u.val.2.2)
    e (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he,_,_,hc⟩)
    f (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hf,_,_,hd⟩)
  subst f; exact (Predicate.upper.inj (hc.symm.trans hd)).1

theorem fired_lit (hl : ∀ l, l ∈ owned.locals ↔ l ∈ N.locals)
    (facts : SelectedOutputFacts owned ∅ O.strictClocks σ P α k H Er F)
    {c : Clock} (h : Fired T u c) : Lit σ P k u := by
  obtain ⟨e,he,m,hc⟩ := h
  have ht := T.upper_ledger_plain_truth σ P α k (O.eligibility owned hl)
    ((facts.1.holds σ P α k).1 facts.2.2.1) (fun c m t I φ hp => O.no_upper c m t I φ ((hl _).mp hp)) he _ _ _ _ _ hc
  have hk : k.val < P.size := by by_contra hn; simp [Judgement.holds,hn] at ht
  exact ⟨hk,by simpa only [PieceTrue, theta, Judgement.holds,dif_pos hk,Predicate.holds, STLTableau.predicateSatisfies] using ht⟩

theorem live_fire (hl : ∀ l, l ∈ owned.locals ↔ l ∈ N.locals) {c d : Clock}
    (h : Live O u c d) : Fired T u c := by
  obtain ⟨m,b,he⟩ := h
  obtain ⟨q,eq,hc⟩ := he
  apply need_up T
  exact ⟨q.val,(hl _).2 q.property.1,Or.inr ⟨⟨q,rfl,hc⟩,_,_,_,eq⟩⟩

end
end STLTableau.Section4.SharedSpare

/-! Relate fresh upper outputs to eligible predicates of the actual successor. -/
namespace STLTableau.Section4.SharedSpare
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

set_option linter.unusedSimpArgs false in
theorem upper_cases {p : Predicate Clock Var} {B : MixedJ Clock Var} (h : RawBranch p B)
    {c : Clock} {m : Marker} {t : TemporalKind} {I : BoundedTimeInterval} {φ : Formula Var}
    (hp : p = .upper c m t (.bounded I) φ) (ha : I.lower ≠ 0) :
    (∃ K ∈ nextPayloads B, Local.terminal ∈ currentLocalSet K) ∨
    ∃ d b q, (∃ K ∈ nextPayloads B,
      Local.predicate (.bounded c d b q t (.bounded I) φ) ∈ currentLocalSet K) ∧
      d ∈ syntaxClocks B ∧ d ≠ c := by
  cases h with
  | @infinite p₀ Bs rule B₀ member =>
    cases p₀ <;> simp [Predicate.ofUnbounded] at hp
  | opening => cases hp
  | @finite p₀ R rule B₀ member =>
    cases p₀ with
    | plain => cases hp
    | bounded => cases hp
    | upper x y z i ψ =>
      simp only [Predicate.ofFinite,Predicate.upper.injEq,TimeInterval.bounded.injEq] at hp
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hp
      cases rule with
      | upperAlways c d b I φ hcd =>
        simp [ExpansionRule.upperAlways] at member
        rcases member with rfl|rfl|rfl|rfl|rfl|rfl
        all_goals simp [ExpansionRule.upperAlways_defer,ExpansionRule.upperAlways_check,
          STLTableau.Judgement.markedLT_eq_clock,STLTableau.Judgement.markedGT_eq_clock,
          Judgement.ofFinite, Predicate.ofFinite, nextPayloads,currentLocalSet,syntaxClocks,
          Ne.symm hcd]
      | upperEventually c d b I φ hcd =>
        simp [ExpansionRule.upperEventually,ha] at member
        rcases member with rfl|rfl|rfl|rfl
        all_goals simp [ExpansionRule.upperEventually_defer,ExpansionRule.upperEventually_check,
          STLTableau.Judgement.markedLT_eq_clock,STLTableau.Judgement.markedGT_eq_clock,
          Judgement.ofFinite, Predicate.ofFinite, nextPayloads,currentLocalSet,syntaxClocks,
          Ne.symm hcd]

theorem nonsimple_interval {u : Sig root} (hu : 2 ≤ res u) :
    ∃ I : BoundedTimeInterval, u.val.2.1 = .bounded I ∧ I.lower ≠ 0 := by
  change 2 ≤ intervalResolution u.val.2.1 at hu
  cases he : u.val.2.1 with
  | unbounded => rw [he] at hu; exact False.elim (by simp [intervalResolution] at hu)
  | bounded I =>
    refine ⟨I,rfl,fun ha => ?_⟩
    have h := I.nonSingular
    rw [ha] at h
    rw [he] at hu
    simp [intervalResolution,ha,div_self h.ne'] at hu

theorem upper_birth (hInput : SafeNormalization J (.ofState N))
    (facts : SelectedOutputFacts owned ∅ O.strictClocks σ P α k H Er F)
    (hn : F.nextPart = some M) (hj : k.val+1 < P.size) (hu : 2 ≤ res u)
    {c : Clock} (h : Fired T u c) :
    ∃ d b q, Local.predicate (.bounded c d b q u.val.1 u.val.2.1 u.val.2.2) ∈ M.locals ∧
      d ∉ (TransitionForm.ofState N).allClocks := by
  obtain ⟨e,he,m,hc⟩ := h
  obtain ⟨I,hI,ha⟩ := nonsimple_interval hu
  rw [hI] at hc ⊢
  rcases upper_cases e.actual hc ha with ⟨K,hK,ht⟩|⟨d,b,q,⟨K,hK,hq⟩,hd,hne⟩
  · have hh := facts.2.2.1.2
    have hk : k.val < P.size := by omega
    simp only [hn,dif_pos hk] at hh
    have heq := hh.2 _ (T.ledger_next_local facts.1 hn he hK ht)
    simp [Local.holds,Local.toJudgement,Judgement.holds] at heq
    omega
  · refine ⟨d,b,q,T.ledger_next_local facts.1 hn he hK hq,?_⟩
    obtain ⟨a,hm,_,hx⟩ := T.ledger_body_name_producer he d hd
      (by rw [hc]; exact hne)
    rw [← hx]; exact T.used_event_outside_input hInput hm

variable (hl : ∀ l, l ∈ owned.locals ↔ l ∈ N.locals) (hnil : owned.nextInputs = [])
    (facts : SelectedOutputFacts owned ∅ O.strictClocks σ P α k H Er F)
    (hk : k.val < P.size) (hn : F.nextPart = some M)

theorem scause (q : BoundedLocal M) :
    ∃ w : NextOriginCause owned O T hk q,
      (O.successor_origins owned T hl hnil facts hk hn).last q = w.last := by
  rcases facts with ⟨hs,he,hh,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  refine ⟨Classical.choice (next_cause_exists owned O T hl hnil hs hh hk hn q),?_⟩
  rfl

theorem born_live {c d : Clock} {b m : Marker}
    (hq : Local.predicate (.bounded c d b m u.val.1 u.val.2.1 u.val.2.2) ∈ M.locals)
    (hd : d ∉ (TransitionForm.ofState N).allClocks)
    (ht : Lit σ P ⟨k.val+1,by omega⟩ u) :
    Live (O.successor_origins owned T hl hnil facts hk hn) u c d := by
  let q : BoundedLocal M := ⟨_,hq,trivial⟩
  refine ⟨b,m,q,rfl,ht.choose,?_⟩
  obtain ⟨w,hw⟩ := scause (O:=O) (T:=T) hl hnil facts hk hn q
  rw [hw]
  cases w with
  | ended w src he _ _ =>
    have hm : Predicate.bounded c d b m u.val.1 u.val.2.1 u.val.2.2 ∈ w.payload.currentPredicates := w.current
    rcases w.entry.actual.next_bounded_source w.occurrence _ _ _ _ _ _ _ hm with
      ⟨b',hs,_⟩|⟨b',hs,_⟩
    · have hb := src.property.2
      rw [←he,hs] at hb; cases hb
    · have hp := src.property.1
      rw [←he,hs] at hp
      apply False.elim; apply hd
      rw [ofState_support]
      exact Or.inl (Or.inr ⟨_,hp,Or.inr rfl⟩)
  | born w hu hf h =>
    have hp : q.val.formula = theta u := by
      dsimp [q,theta]; cases u.val.1 <;> rfl
    have h' : PieceTrue σ P q.val.formula ⟨k.val+1,ht.choose⟩ := by
      rw [hp]; exact ht.choose_spec
    exact connected_trans (connected_symm (connected_adjacent rfl h h')) (blockOf_connected _ _ h)

theorem live_born {c d : Clock}
    (h : Live (O.successor_origins owned T hl hnil facts hk hn) u c d) : Fired T u c := by
  obtain ⟨b,m,q,he,hj,hc⟩ := h
  obtain ⟨w,hw⟩ := scause (O:=O) (T:=T) hl hnil facts hk hn q
  rw [hw] at hc
  cases w with
  | ended w src hs hf hb =>
    have he' := O.is_end src
    rw [hf] at he'
    have ht : k.val+1 ≤ (O.last src).val :=
      connected_le_end ⟨O.last src,he'⟩ ⟨k.val+1,hj⟩ hc
    omega
  | born w hu hf h =>
    have hm := w.current
    rw [he] at hm
    rcases w.entry.actual.next_bounded_source w.occurrence _ _ _ _ _ _ _ hm with
      ⟨b',hs,_⟩|⟨b',hs,_⟩
    · exact ⟨_,w.in_ledger,_,hs⟩
    · obtain ⟨_,_,_,_,_,hu⟩ := hu
      rw [hu] at hs; cases hs

end
end STLTableau.Section4.SharedSpare
