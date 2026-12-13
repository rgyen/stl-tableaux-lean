/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Bounds.SelectedSuccessorSlotCount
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

end STLTableau.Section4.Finiteness.SideBounds
