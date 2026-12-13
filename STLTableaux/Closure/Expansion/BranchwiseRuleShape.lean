import STLTableaux.Closure.Correctness.MixedConcreteClosure
import STLTableaux.Finiteness.Derivation.Branches.RawBranchCanonical

namespace STLTableau.Section3.ConcreteContextual
open STLTableau.Section4.Finiteness (RawBranch timedFormula)
open scoped STL
variable {Clock Var : Type*} [DecidableEq Clock]

omit [DecidableEq Clock] in
theorem reset_ext {Λ Μ : ClockResetSet Clock} (h : Λ.value = Μ.value) : Λ = Μ := by
  cases Λ; cases Μ; cases h; rfl

omit [DecidableEq Clock] in
private theorem reset_union_empty_right (Λ : ClockResetSet Clock) :
    Λ.union ClockResetSet.empty = Λ := by
  apply reset_ext
  funext x
  simp [ClockResetSet.union, ClockResetSet.empty]
  cases Λ.value x <;> rfl

omit [DecidableEq Clock] in
theorem reset_union_empty_left (Λ : ClockResetSet Clock) :
    ClockResetSet.empty.union Λ = Λ := by
  apply reset_ext
  rfl

omit [DecidableEq Clock] in
@[simp] theorem underReset_empty_branchwise (F : TransitionForm Clock Var) :
    F.underReset ClockResetSet.empty = F := by
  cases F with
  | mk S N => cases S; simp [TransitionForm.underReset, reset_union_empty_right]

def openingForm (c : Clock) (m : Marker) (k : TemporalKind) (I : TimeInterval)
    (φ : Formula Var) : TransitionForm Clock Var :=
  (TransitionForm.ofState ((StateForm.ofLocal (.predicate (.upper c m k I φ))).union
    (StateForm.ofLocal (.marker m)))).underReset (ClockResetSet.singleton c 0)

@[simp] theorem openingForm_next (c : Clock) (m : Marker) (k : TemporalKind)
    (I : TimeInterval) (φ : Formula Var) : (openingForm c m k I φ).nextPart = none := rfl

@[simp] theorem openingForm_resets (c : Clock) (m : Marker) (k : TemporalKind)
    (I : TimeInterval) (φ : Formula Var) :
    (openingForm c m k I φ).current.resets = ClockResetSet.singleton c 0 := by
  change (ClockResetSet.empty.union ClockResetSet.empty).union _ = _
  simp only [reset_union_empty_left]

theorem mixed_opening_branch (c : Clock) (m : Marker) (k : TemporalKind) (I : TimeInterval)
    (φ : Formula Var) (Λ : ClockResetSet Clock) :
    ConcreteMixed.catalogue.Branch (.plain (timedFormula k I φ)) Λ
      ((openingForm c m k I φ).underReset Λ) := by
  cases I with
  | bounded I =>
    left
    cases k with
    | always =>
      refine ⟨_, _, ⟦c ↦ᶜ 0⟧ ·ⱼ (STLTableau.Judgement.predicate (.upper c m .always I φ) ∧ⱼ lty[m]),
        _, rfl, .openAlways c I φ, ?_, rfl, rfl⟩
      cases m <;> simp [ExpansionRule.openAlways]
    | eventually =>
      refine ⟨_, _, ⟦c ↦ᶜ 0⟧ ·ⱼ
        (STLTableau.Judgement.predicate (.upper c m .eventually I φ) ∧ⱼ lty[m]),
        _, rfl, .openEventually c I φ, ?_, rfl, rfl⟩
      cases m <;> simp [ExpansionRule.openEventually]
  | unbounded a => exact Or.inr (Or.inr ⟨c, m, k, a, φ, _, by cases k <;> rfl, rfl, rfl⟩)

@[simp] theorem openingForm_current_mem (c : Clock) (m : Marker) (k : TemporalKind)
    (I : TimeInterval) (φ : Formula Var) (q : Predicate Clock Var) :
    Local.predicate q ∈ (openingForm c m k I φ).current.locals ↔ q = .upper c m k I φ := by
  simp [openingForm, TransitionForm.underReset, TransitionForm.ofState,
    StateForm.union, StateForm.ofLocal]

theorem mixed_raw {p : Predicate Clock Var} {R : TransitionForm Clock Var}
    (h : ConcreteMixed.catalogue.Branch p ClockResetSet.empty R) :
    ∃ J, RawBranch p J ∧ TransitionForm.normalize? J = some R := by
  rcases h with h | h | h
  · obtain ⟨p₀, E, J, F, rfl, hE, hJ, hn, rfl⟩ := h
    exact ⟨_, .finite hE hJ, by simpa using hn⟩
  · obtain ⟨p₀, E, J, F, rfl, hE, hJ, hn, rfl⟩ := h
    exact ⟨_, .infinite hE hJ, by simpa using hn⟩
  · obtain ⟨c, m, k, a, φ, F, rfl, hn, rfl⟩ := h
    exact ⟨_, .opening c m k a φ, by simpa using hn⟩

theorem mixed_current_reset_zero {p : Predicate Clock Var} {R : TransitionForm Clock Var}
    (h : ConcreteMixed.catalogue.Branch p ClockResetSet.empty R)
    {c : Clock} {a : NNReal} (hr : R.current.resets.value c = some a) : a = 0 := by
  obtain ⟨J, hJ, hn⟩ := mixed_raw h
  obtain ⟨F, hF, _⟩ := hJ.safe_normalization
  have he : F = R := Option.some.inj (hF.normalizes.symm.trans hn)
  subst R
  obtain ⟨M, L, N, C, hshape, hstruct, hw, hlen, hflat, hm, hsafe, hd, hs, hmap⟩ :=
    hJ.canonical_with_exact_reset_map
  rw [STLTableau.Section4.Finiteness.safe_reset_map hF, ← hmap] at hr
  rcases hm with rfl | ⟨d, rfl⟩
  · cases hr
  · by_cases he : c = d
    · subst c
      have hv : (some (0 : NNReal)) = some a := by
        simpa only [ClockResetSet.singleton, eq_self, if_true] using hr
      exact (Option.some.inj hv).symm
    · have hv : (none : Option NNReal) = some a := by
        simpa only [ClockResetSet.singleton, if_neg he] using hr
      cases hv

end STLTableau.Section3.ConcreteContextual
