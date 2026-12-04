import STLTableauxArchive.Closure.FaithfulAlphaSubsumption
import STLTableaux.Closure.Expansion.BranchwiseRuleShape
import STLTableauxArchive.Closure.Catalogue.FaithfulContextualCatalogue
import STLTableaux.Finiteness.Derivation.Branches.RawBranchCurrentShape
import STLTableaux.Finiteness.Derivation.Branches.RawBranchUpperShape

/-! Shape lemmas for contextual branches used by the archived alpha ranking. -/
namespace STLTableau.Section3.ConcreteContextual
open STLTableau.Section4.Finiteness (timedFormula)
variable {Clock Var : Type*} [DecidableEq Clock]

private theorem reset_rename_singleton (e : Equiv.Perm Clock) (c : Clock) :
    (ClockResetSet.singleton c 0).rename e = ClockResetSet.singleton (e c) 0 := by
  apply reset_ext
  funext d
  have h : e.symm d = c ↔ d = e c := by
    constructor <;> intro h
    · simpa using congrArg e h
    · simp [h]
  simp only [ClockResetSet.rename, ClockResetSet.singleton, h]

theorem opening_branch (c : Clock) (m : Marker) (k : TemporalKind) (I : TimeInterval)
    (φ : Formula Var) (Λ : ClockResetSet Clock) :
    Branch (.plain (timedFormula k I φ)) Λ ((openingForm c m k I φ).underReset Λ) := by
  refine ⟨(openingForm c m k I φ).underReset ClockResetSet.empty, _,
    mixed_opening_branch c m k I φ _, ?_, rfl⟩
  rw [underReset_empty_branchwise]
  exact .refl _

theorem branch_no_bounded_child {p : Predicate Clock Var} {Λ : ClockResetSet Clock}
    {B : TransitionForm Clock Var} (h : Branch p Λ B)
    (c d : Clock) (m n : Marker) (k : TemporalKind) (I : TimeInterval) (φ : Formula Var) :
    Local.predicate (.bounded c d m n k I φ) ∉ B.current.locals := by
  obtain ⟨R, A, hR, ha, rfl⟩ := h
  obtain ⟨J, hJ, hn⟩ := mixed_raw hR
  let Q : Predicate Clock Var → Prop := fun q => match q with | .bounded .. => False | _ => True
  have hQR : ∀ q, Local.predicate q ∈ R.current.locals → Q q := by
    intro q hq
    cases q with
    | plain | upper => trivial
    | bounded =>
      exact hJ.no_current_bounded _ _ _ _ _ _ _
        ((TransitionForm.normalize_currentPredicates J hn _).1 hq)
  have hQA := (ha.current_property Q (by intro e q; cases q <;> rfl)).2 hQR
  exact hQA _

private theorem opening_outer (e : Equiv.Perm Clock) (c : Clock) (m : Marker)
    (k : TemporalKind) (I : TimeInterval) (φ : Formula Var) :
    (openingForm c m k I φ).alphaOuter e = openingForm (e c) m k I φ := by
  simp [openingForm, TransitionForm.alphaOuter, TransitionForm.underReset, TransitionForm.ofState,
    StateForm.alphaReset, StateForm.rename, StateForm.union, StateForm.ofLocal,
    reset_union_empty_left, Set.image_insert_eq, Local.rename, Predicate.rename,
    reset_rename_singleton]

omit [DecidableEq Clock] in
private theorem alphaOuter_inverse_shape (F : TransitionForm Clock Var) (e : Equiv.Perm Clock) :
    (F.alphaOuter e).alphaOuter e.symm = F := by
  have hs : ∀ S : StateForm Clock Var, (S.rename e).rename e.symm = S := by
    intro S
    have hl : ∀ l : Local Clock Var, (l.rename e).rename e.symm = l := by
      intro l; cases l with
      | terminal | marker => rfl
      | predicate p => cases p <;> simp [Local.rename, Predicate.rename]
    have hg : ∀ g : Guard Clock, (g.rename e).rename e.symm = g := by
      intro g; cases g; simp [Guard.rename]
    have hr : (S.resets.rename e).rename e.symm = S.resets := by
      apply reset_ext
      funext x
      simp [ClockResetSet.rename]
    cases S
    simp [StateForm.rename, Set.image_image, hl, hg, hr]
  have ha : ∀ S : StateForm Clock Var, (S.alphaReset e).alphaReset e.symm = S := by
    intro S
    have h := hs S
    have hh := congrArg (fun R : StateForm Clock Var =>
      StateForm.mk S.guards S.guards_finite R.resets R.locals R.locals_finite) h
    cases S
    exact hh
  cases F with
  | mk S N => cases N <;> simp [TransitionForm.alphaOuter, ha, hs]

private theorem alpha_opening {F G : TransitionForm Clock Var}
    (h : F.AlphaEquivalent G) (m : Marker) (k : TemporalKind) (I : TimeInterval) (φ : Formula Var) :
    (∃ c, F = openingForm c m k I φ) ↔ (∃ c, G = openingForm c m k I φ) := by
  induction h with
  | refl => rfl
  | outer F e _ =>
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨e.symm c, ?_⟩
      calc
        F = (F.alphaOuter e).alphaOuter e.symm := (alphaOuter_inverse_shape F e).symm
        _ = _ := by rw [hc, opening_outer]
    · rintro ⟨c, rfl⟩; exact ⟨e c, opening_outer e c m k I φ⟩
  | next F e _ =>
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      calc
        F = (F.alphaNext e).alphaNext e.symm := (F.alphaNext_inverse e).symm
        _ = _ := by rw [hc]; rfl
    · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

theorem branch_upper_child {p : Predicate Clock Var} {Λ : ClockResetSet Clock}
    {B : TransitionForm Clock Var} (h : Branch p Λ B)
    {c : Clock} {m : Marker} {k : TemporalKind} {I : TimeInterval} {φ : Formula Var}
    (hq : Local.predicate (.upper c m k I φ) ∈ B.current.locals) :
    p = .plain (timedFormula k I φ) ∧ B = (openingForm c m k I φ).underReset Λ := by
  obtain ⟨R, A, hR, ha, rfl⟩ := h
  obtain ⟨J, hJ, hn⟩ := mixed_raw hR
  let Q : Predicate Clock Var → Prop := fun q => match q with
    | .upper _ m' k' I' φ' => ¬ (m' = m ∧ k' = k ∧ I' = I ∧ φ' = φ)
    | _ => True
  have h : ¬ (∀ q, Local.predicate q ∈ R.current.locals → Q q) := by
    intro h
    exact ((ha.current_property Q (by intro e q; cases q <;> rfl)).2 h) _ hq ⟨rfl,rfl,rfl,rfl⟩
  classical
  push Not at h
  obtain ⟨q, hqR, hq⟩ := h
  cases q with
  | plain | bounded => exact (hq trivial).elim
  | upper c' m' k' I' φ' =>
    have hEq : m' = m ∧ k' = k ∧ I' = I ∧ φ' = φ := by simpa [Q] using hq
    rcases hEq with ⟨hm,hk,hI,hφ⟩
    subst m'; subst k'; subst I'; subst φ'
    obtain ⟨hp, rfl⟩ := hJ.current_upper_opening c' m k I φ
      ((TransitionForm.normalize_currentPredicates J hn _).1 hqR)
    have hR' : openingForm c' m k I φ = R := Option.some.inj hn
    obtain ⟨x, rfl⟩ := (alpha_opening ha m k I φ).2 ⟨c', hR'.symm⟩
    have hc : Predicate.upper c m k I φ = .upper x m k I φ :=
      (openingForm_current_mem x m k I φ _).1 hq
    injection hc with hc
    subst x
    exact ⟨hp, rfl⟩

theorem alpha_current_reset_zero {p : Predicate Clock Var} {R A : TransitionForm Clock Var}
    (h : ConcreteMixed.catalogue.Branch p ClockResetSet.empty R) (ha : A.AlphaEquivalent R)
    {c : Clock} {a : NNReal} (hr : A.current.resets.value c = some a) : a = 0 := by
  let Q : StateForm Clock Var → Prop := fun S =>
    ∀ c a, S.resets.value c = some a → a = 0
  have hQ : ∀ S e, Q (S.alphaReset e) ↔ Q S := by
    intro S e
    constructor
    · intro h c a hc
      apply h (e c) a
      simpa [StateForm.alphaReset, StateForm.rename, ClockResetSet.rename] using hc
    · intro h c a hc
      exact h (e.symm c) a hc
  have hobs : Q A.current ↔ Q R.current := by
    clear h hr
    induction ha with
    | refl => rfl
    | outer F e _ => exact hQ F.current e
    | next => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
  exact hobs.2 (fun _ _ => mixed_current_reset_zero h) c a hr

end STLTableau.Section3.ConcreteContextual
