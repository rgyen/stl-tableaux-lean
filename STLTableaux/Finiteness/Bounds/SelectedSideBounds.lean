/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Bounds.SelectedRetainedCount
import STLTableaux.Finiteness.Derivation.Selection.SelectedSuccessorOrigins
import STLTableaux.Finiteness.Derivation.NormalizationRenaming
import STLTableaux.Finiteness.Derivation.ResetTrimming
import STLTableaux.Tableau.Construction.TableauState

/-! Separate per-formula bounds for completed labels in Lemma 4.36.
All counts are taken after clock allocation and trimming. -/
namespace STLTableau.Section4.Finiteness.SideBounds
open Section3 ResetTrimming
local notation "StateForm" => Section3.StateForm
local notation "TransitionForm" => Section3.TransitionForm

variable {Clock Var : Type*}

/-- All clock names and endpoint markers count in the same syntactic family.
Only identical local predicates within this one state form are deduplicated. -/
noncomputable def family (N : StateForm Clock Var) (kind : TemporalKind)
    (I : TimeInterval) (φ : Formula Var) (two : Bool) : Finset (Local Clock Var) := by
  classical
  exact N.locals_finite.toFinset.filter fun l =>
    if two then ∃ c d m r, l = .predicate (.bounded c d m r kind I φ)
    else ∃ c m, l = .predicate (.upper c m kind I φ)

def WithinSide (N : StateForm Clock Var) (upper : ℕ) : Prop :=
  ∀ kind I φ, (family N kind I φ true).card ≤ intervalResolution I ∧
    (family N kind I φ false).card ≤ upper

/-- The stored generator and next input have no one-clock locals.
The current side may also retain one upper source per family. -/
def Selected (s : ClosureState Clock Var) : Prop :=
  WithinSide s.generator 0 ∧ WithinSide s.form.current 1 ∧
    ∀ M, s.form.nextPart = some M → WithinSide M 0

/-- A looser test, using the same resolution for both arities but
keeping the current and next counts separate. -/
def Separate (s : ClosureState Clock Var) : Prop :=
  ∀ kind I φ two,
    (family s.form.current kind I φ two).card ≤ intervalResolution I ∧
    ∀ M, s.form.nextPart = some M → (family M kind I φ two).card ≤ intervalResolution I

theorem Selected.separate {s : ClosureState Clock Var} (h : Selected s) : Separate s := by
  intro kind I φ two
  have hc := h.2.1 kind I φ
  constructor
  · cases two with
    | false => exact hc.2.trans (interval_resolution_pos I)
    | true => exact hc.1
  · intro M hn
    have hm := h.2.2 M hn kind I φ
    cases two with
    | false => exact hm.2.trans (Nat.zero_le _)
    | true => exact hm.1

/-- Count both arities in one and the same current label. -/
def Joint (D : StateForm Clock Var) : Prop :=
  ∀ kind I φ, (family D kind I φ false).card + (family D kind I φ true).card ≤
    intervalResolution I

def ResolutionOneCase (I : TimeInterval) : Prop :=
  match I with
  | .bounded J => J.lower = 0
  | .unbounded _ => True

theorem unit_resolution (I : TimeInterval) (hu : ResolutionOneCase I) :
    intervalResolution I = 1 := by
  cases I with
  | unbounded => rfl
  | bounded J =>
    change J.lower = 0 at hu
    have hp : 0 < J.upper := hu ▸ J.nonSingular
    simp [intervalResolution, hu, div_self hp.ne']

def AtMostOne (s : ClosureState Clock Var) : Prop :=
  ∀ kind I φ, ResolutionOneCase I →
    (family s.form.current kind I φ false).card + (family s.form.current kind I φ true).card ≤ 1

theorem no_coexistence {D : StateForm Clock Var} (h : Joint D) (kind : TemporalKind)
    (I : TimeInterval) (φ : Formula Var) (hu : ResolutionOneCase I)
    (c d f : Clock) (m b r : Marker)
    (ho : Local.predicate (.upper c m kind I φ) ∈ D.locals)
    (ht : Local.predicate (.bounded d f b r kind I φ) ∈ D.locals) : False := by
  classical
  have h1 : (family D kind I φ false).Nonempty :=
    ⟨_, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ho,
      by simp only [Bool.false_eq_true, if_false]; exact ⟨_, _, rfl⟩⟩⟩
  have h2 : (family D kind I φ true).Nonempty :=
    ⟨_, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ht,
      by simp only [if_true]; exact ⟨_, _, _, _, rfl⟩⟩⟩
  have hb := h kind I φ
  rw [unit_resolution I hu] at hb
  have := Finset.card_pos.mpr h1
  have := Finset.card_pos.mpr h2
  omega

private theorem pullLocal {N D : StateForm Clock Var} (e : Equiv.Perm Clock)
    (h : D.locals = Local.rename e '' N.locals) (l : Local Clock Var) (hl : l ∈ D.locals) :
    Local.rename e.symm l ∈ N.locals ∧ Local.rename e (Local.rename e.symm l) = l := by
  rw [h] at hl
  obtain ⟨x, hx, rfl⟩ := hl
  have inv : Local.rename e.symm (Local.rename e x) = x := by
    cases x with
    | predicate p => cases p <;> simp [Local.rename, Predicate.rename]
    | _ => rfl
  rw [inv]
  exact ⟨hx, rfl⟩

variable [DecidableEq Clock] {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    {N : StateForm Clock Var}

/-- Count after the fixed-palette assignment and reset trimming. -/
theorem input_side (O : InputOrigins σ P α k N) (e : Equiv.Perm Clock)
    {D : StateForm Clock Var} (h : D.locals = Local.rename e '' N.locals) :
    WithinSide D 0 := by
  classical
  intro kind I φ
  constructor
  · refine le_trans ?_ (O.boundedFamily_card_le_resolution kind I φ)
    apply Finset.card_le_card_of_surjOn (fun q => Local.rename e (.predicate q.val))
    intro l hl
    obtain ⟨hl, hb⟩ := Finset.mem_filter.mp hl
    simp only [if_true] at hb
    obtain ⟨c, d, m, r, rfl⟩ := hb
    obtain ⟨hp, he⟩ := pullLocal e h _ ((Set.Finite.mem_toFinset _).mp hl)
    let q : BoundedLocal N :=
      ⟨.bounded (e.symm c) (e.symm d) m r kind I φ, hp, trivial⟩
    exact ⟨q, (mem_boundedFamily _ _ _ _ _).mpr ⟨_, _, _, _, rfl⟩, he⟩
  · apply Nat.le_zero.mpr
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨hl, hu⟩ := Finset.mem_filter.mp hl
    simp only [Bool.false_eq_true, if_false] at hu
    obtain ⟨c, m, rfl⟩ := hu
    exact O.no_upper (e.symm c) m kind I φ
      (pullLocal e h _ ((Set.Finite.mem_toFinset _).mp hl)).1

/-- Same selected tree for both counts. The current clocked labels are
exactly the retained clocked sources in the ledger. A boundary merge does not itself
add a retained source. -/
theorem output_sides (O : InputOrigins σ P α k N)
    {J H Er : MixedJ Clock Var} {W : Set Clock} {owned : OwnedPending J N.resets W}
    {F : TransitionForm Clock Var}
    (T : SelectedTree O.eligible O.strictClocks owned H Er)
    (hLocal : ∀ l, l ∈ owned.locals ↔ l ∈ N.locals) (hnil : owned.nextInputs = [])
    (facts : SelectedOutputFacts owned ∅ O.strictClocks σ P α k H Er F)
    (e : Equiv.Perm Clock) :
    WithinSide (trim (renameTransition e F)).current 1 ∧
    ∀ D, (trim (renameTransition e F)).nextPart = some D → WithinSide D 0 := by
  classical
  constructor
  · intro kind I φ
    let D := (trim (renameTransition e F)).current
    have h : D.locals = Local.rename e '' F.current.locals := rfl
    constructor
    · refine le_trans ?_ ((T.boundedFamilyEvents_card_le O hLocal kind I φ).trans
        (O.boundedFamily_card_le_resolution kind I φ))
      apply Finset.card_le_card_of_surjOn (fun x => Local.rename e (.predicate x.source))
      intro l hl
      obtain ⟨hl, hb⟩ := Finset.mem_filter.mp hl
      simp only [if_true] at hb
      obtain ⟨c, d, m, r, rfl⟩ := hb
      obtain ⟨hp, he⟩ := pullLocal e h _ ((Set.Finite.mem_toFinset _).mp hl)
      obtain ⟨x, hx, hs⟩ := (T.normalized_retained_nonatomic_iff facts.1
        (.bounded (e.symm c) (e.symm d) m r kind I φ) (by simp [Predicate.IsAtomic])).mp hp
      exact ⟨x, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, _, _, _, _, hs⟩,
        by dsimp only; rw [hs]; exact he⟩
    · refine le_trans ?_ (T.upperFamilyEvents_card_le_one O hLocal kind I φ)
      apply Finset.card_le_card_of_surjOn (fun x => Local.rename e (.predicate x.source))
      intro l hl
      obtain ⟨hl, hu⟩ := Finset.mem_filter.mp hl
      simp only [Bool.false_eq_true, if_false] at hu
      obtain ⟨c, m, rfl⟩ := hu
      obtain ⟨hp, he⟩ := pullLocal e h _ ((Set.Finite.mem_toFinset _).mp hl)
      obtain ⟨x, hx, hs⟩ := (T.normalized_retained_nonatomic_iff facts.1
        (.upper (e.symm c) m kind I φ) (by simp [Predicate.IsAtomic])).mp hp
      exact ⟨x, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, _, _, hs⟩,
        by dsimp only; rw [hs]; exact he⟩
  · intro D hd
    change (F.nextPart.map (Section3.StateForm.rename e)).map trimState = some D at hd
    cases hn : F.nextPart with
    | none => simp [hn] at hd
    | some M =>
      simp only [hn, Option.map_some, Option.some.injEq] at hd
      subst D
      have hk : k.val < P.size := by
        by_contra h
        have hnext := facts.2.2.1.2
        simp [hn, h] at hnext
      exact input_side (InputOrigins.successor_origins O owned T hLocal hnil facts hk hn) e rfl

theorem output_joint (O : InputOrigins σ P α k N)
    {J H Er : MixedJ Clock Var} {W : Set Clock} {owned : OwnedPending J N.resets W}
    {F : TransitionForm Clock Var}
    (T : SelectedTree O.eligible O.strictClocks owned H Er)
    (hLocal : ∀ l, l ∈ owned.locals ↔ l ∈ N.locals) (hnil : owned.nextInputs = [])
    (facts : SelectedOutputFacts owned ∅ O.strictClocks σ P α k H Er F)
    (e : Equiv.Perm Clock) :
    Joint (trim (renameTransition e F)).current := by
  classical
  intro kind I φ
  let D := (trim (renameTransition e F)).current
  have h : D.locals = Local.rename e '' F.current.locals := rfl
  have hside := (output_sides O T hLocal hnil facts e).1 kind I φ
  by_cases hz : (family D kind I φ false).card = 0
  · change (family D kind I φ false).card + _ ≤ _
    rw [hz, Nat.zero_add]
    exact hside.1
  have ht : Judgement.holds σ P α k (.predicate (.plain (timedFormula kind I φ))) := by
    obtain ⟨l, hl⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
    obtain ⟨hl, hu⟩ := Finset.mem_filter.mp hl
    simp only [Bool.false_eq_true, if_false] at hu
    obtain ⟨c, m, rfl⟩ := hu
    obtain ⟨hp, _⟩ := pullLocal e h _ ((Set.Finite.mem_toFinset _).mp hl)
    obtain ⟨x, hx, hs⟩ := (T.normalized_retained_nonatomic_iff facts.1
      (.upper (e.symm c) m kind I φ) (by simp [Predicate.IsAtomic])).mp hp
    exact T.upper_ledger_plain_truth σ P α k (O.eligibility owned hLocal)
      ((facts.1.holds σ P α k).1 facts.2.2.1)
      (fun d m' t I' ψ hm => O.no_upper d m' t I' ψ ((hLocal _).1 hm))
      hx _ _ _ _ _ hs
  have hk : k.val < P.size := by
    by_contra hn
    simp [Judgement.holds, hn] at ht
  have htrue : TruthPartitionIntervals.PieceTrue σ P (timedFormula kind I φ) ⟨k.val,hk⟩ := by
    simpa only [TruthPartitionIntervals.PieceTrue,Judgement.holds,dif_pos hk,Predicate.holds,
      STLTableau.predicateSatisfies] using ht
  have hb : (family D kind I φ true).card ≤ (O.endedFamily kind I φ).card := by
    apply Finset.card_le_card_of_surjOn (fun q => Local.rename e (.predicate q.val))
    intro l hl
    obtain ⟨hl, hl'⟩ := Finset.mem_filter.mp hl
    simp only [if_true] at hl'
    obtain ⟨c, d, m, r, rfl⟩ := hl'
    obtain ⟨hp, he⟩ := pullLocal e h _ ((Set.Finite.mem_toFinset _).mp hl)
    obtain ⟨x, hx, hs⟩ := (T.normalized_retained_nonatomic_iff facts.1
      (.bounded (e.symm c) (e.symm d) m r kind I φ) (by simp [Predicate.IsAtomic])).mp hp
    have hbounded : IsBoundedPredicate x.source := by rw [hs]; trivial
    let q : BoundedLocal N := ⟨x.source,
      (hLocal _).1 (T.bounded_ledger_origin hx hbounded), hbounded⟩
    have hmem : q ∈ boundedFamily N kind I φ :=
      (mem_boundedFamily _ _ _ _ _).mpr ⟨_, _, _, _, hs⟩
    refine ⟨q, Finset.mem_filter.mpr ⟨hmem, fun hconn =>
      T.ledger_source_not_eligible hx ⟨q, rfl, hconn⟩⟩, ?_⟩
    dsimp only [q]
    rw [hs]
    exact he
  rw [Nat.add_comm]
  exact (Nat.add_le_add hb hside.2).trans
    (O.endedFamily_card_add_one_le_resolution kind I φ hk htrue)

/-- For slot ownership we need the same count before the output permutation.
The disjointness field of SelectedOutputFacts may be weakened to the empty set. -/
theorem joint_current (O : InputOrigins σ P α k N)
    {J H Er : MixedJ Clock Var} {W A : Set Clock} {owned : OwnedPending J N.resets W}
    {F : TransitionForm Clock Var}
    (T : SelectedTree O.eligible O.strictClocks owned H Er)
    (hLocal : ∀ l, l ∈ owned.locals ↔ l ∈ N.locals) (hnil : owned.nextInputs = [])
    (facts : SelectedOutputFacts owned A O.strictClocks σ P α k H Er F) :
    Joint F.current := by
  have h0 : SelectedOutputFacts owned ∅ O.strictClocks σ P α k H Er F := by
    obtain ⟨a,b,c,d,e,f,g,h,i,j,_,m⟩ := facts
    exact ⟨a,b,c,d,e,f,g,h,i,j,by simp,m⟩
  intro kind I φ
  have h := output_joint O T hLocal hnil h0 (Equiv.refl Clock) kind I φ
  have hl : (trim (renameTransition (Equiv.refl Clock) F)).current.locals =
      F.current.locals := by
    change Local.rename (Equiv.refl Clock) '' F.current.locals = F.current.locals
    have hid : (Local.rename (Equiv.refl Clock) : Local Clock Var → _) = id := by
      funext l
      cases l with
      | predicate p => cases p <;> rfl
      | _ => rfl
    rw [hid, Set.image_id]
  simpa only [family, hl] using h
end STLTableau.Section4.Finiteness.SideBounds
