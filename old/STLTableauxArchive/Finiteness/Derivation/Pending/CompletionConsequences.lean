/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Finiteness.Derivation.Pending.PendingBoundaryChild
import STLTableaux.Finiteness.Derivation.Pending.PendingCompletionBase
import STLTableaux.Finiteness.Derivation.Pending.PendingComplexityBarrier
import STLTableaux.Finiteness.Derivation.Pending.PendingFixedGuardSupport
import STLTableaux.Finiteness.Derivation.Pending.PendingMaximalSelection
import STLTableauxArchive.Finiteness.Derivation.Pending.CompletionBounds

/-! Derived guards, weights and ownership certificates for pending completion steps. -/

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

/-- Optional bounded-to-upper alone has equal potential. Its immediately
selected actual upper expansion gives strict descent, so it is one induction
step rather than an unjustified standalone decreasing rewrite. -/
theorem optional_upper_expansion_weight_lt [DecidableEq Clock]
    (R : ClockResetSet Clock) (c d : Clock) (m ℓ : Marker) (kind : TemporalKind)
    (I : TimeInterval) (φ : Formula Var) (Γ B : MixedJ Clock Var)
    (h : RawBranch (.upper c m kind I φ) B) :
    pendingWeight (.conj B (.conj (.marker ℓ) (withBoundaryGuard c (Marker.imp ℓ m) Γ))) <
    pendingWeight (.reset R (.conj (.predicate (.bounded c d m (¬ₘ ℓ) kind I φ))
      (.conj (.marker ℓ) Γ))) := by
  have hlt := Nat.add_lt_add_right h.pendingWeight_lt_source (pendingWeight Γ)
  simpa [pendingWeight,pendingWeight_boundaryGuard,Predicate.IsAtomic,Predicate.complexity] using hlt

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

/-- Both surviving old locals and actual new current children exclude the plain
companion when a maximal source at or below the upper rank is expanded. -/
theorem maximal_replacement_no_plain_timed [DecidableEq Clock]
    (left right : List (Local Clock Var)) (p : Predicate Clock Var)
    (hmax : ∀ q, Local.predicate q ∈ left ++ Local.predicate p :: right →
      ¬q.IsAtomic → q.complexity ≤ p.complexity)
    {B : MixedJ Clock Var} (hB : RawBranch p B)
    (c : Clock) (m : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (hp : p.complexity ≤ (Predicate.upper c m kind I φ).complexity) :
    ¬(Predicate.plain (timedFormula kind I φ) ∈ B.currentPredicates ∨
      Local.predicate (Predicate.plain (timedFormula kind I φ)) ∈ left ++ right) := by
  intro hq
  rcases hq with hnew | hold
  · exact hB.no_plain_timed_of_le_upper c m kind I φ hp hnew
  · apply maximal_no_plain_timed _ p hmax c m kind I φ hp
    simp only [List.mem_append, List.mem_cons] at hold ⊢
    tauto

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

/-- Clock-free initial formulas establish ownership without any clock or
neutral-current requirement. The empty common reset is explicit and harmless. -/
def OwnedPending.plain_root (φ : Formula Var) :
    OwnedPending (Section3.Judgement.predicate (.plain φ) : MixedJ Clock Var) ClockResetSet.empty ∅ := by
  refine ⟨[],[.predicate (.plain φ)],[],.reset ClockResetSet.empty (.predicate (.plain φ)),
    rfl,?_,?_,by simp,?_,?_,by simp,?_,?_,?_,Set.finite_empty,?_⟩
  · exact .symm (.resetUnused ClockResetSet.empty _ (by
      change Disjoint ClockResetSet.empty.clocks ∅
      exact Set.disjoint_empty _))
  · exact le_rfl
  · intro p q hp hq hne
    have hp' : p = .plain φ := by simpa using hp
    have hq' : q = .plain φ := by simpa using hq
    exact False.elim (hne (hp'.trans hq'.symm))
  · intro p K hp hK
    cases hK
  · intro K hK
    cases hK
  · intro hlocals
    cases hlocals
  · refine ⟨_,.reset ClockResetSet.empty (.predicate _) ?_⟩
    apply Set.disjoint_left.2
    intro c hc hg
    obtain ⟨g,hg,_⟩ := hg
    exact False.elim hg
  · simp only [syntaxClocks,empty_reset_clocks,Set.union_empty ]
    exact Set.Subset.refl _

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness.PendingCompletionBase
open Section3
variable {Clock Var : Type*} [DecidableEq Clock]

theorem zero_completion (J : MixedJ Clock Var) (hz : pendingWeight J = 0)
    {F : Section3.TransitionForm Clock Var} (hsafe : SafeNormalization J F) :
    Nonempty (Resolve J J J) ∧ F.atomicProjection = F ∧ SafeNormalization J F.atomicProjection :=
  ⟨nonempty_resolve_zero J hz,projection_fixed J hz hsafe,erased_safe J hz hsafe⟩

end STLTableau.Section4.Finiteness.PendingCompletionBase

namespace STLTableau.Section4.Finiteness.PendingCollection
open Section3
variable {Clock Var : Type*}

/-- Collection preserves literal absence as well as successful nonempty folds. -/
theorem fold_collect_none_iff {α : Type*} (L : List α) (f : α → MixedJ Clock Var)
    (tail : List (MixedJ Clock Var)) :
    foldCurrent ((collect L).map f ++ tail) = none ↔ foldCurrent (L.map f ++ tail) = none := by
  simp only [foldCurrent_none_iff,List.append_eq_nil_iff,List.map_eq_nil_iff,collect_eq_nil]

end STLTableau.Section4.Finiteness.PendingCollection

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

/-- Replacing a maximal current source by an actual raw branch introduces only
strictly smaller current children. Surviving old nonatomic locals stay at most
as complex as the selected source. -/
theorem maximal_raw_branch_replacement [DecidableEq Clock]
    {p : Predicate Clock Var} {B : MixedJ Clock Var}
    (left right : List (Local Clock Var))
    (hmax : ∀ q, Local.predicate q ∈ left ++ Local.predicate p :: right →
      ¬q.IsAtomic → q.complexity ≤ p.complexity)
    (hB : RawBranch p B) :
    (∀ q ∈ B.currentPredicates, q.complexity < p.complexity) ∧
    (∀ q, q ∈ B.currentPredicates ∨ Local.predicate q ∈ left ++ right →
      ¬q.IsAtomic → q.complexity ≤ p.complexity) := by
  refine ⟨hB.current_smaller, ?_⟩
  intro q hq hna
  rcases hq with hnew | hold
  · exact (hB.current_smaller q hnew).le
  · apply hmax q _ hna
    simp only [List.mem_append, List.mem_cons] at hold ⊢
    tauto

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

/-- Every current predicate in the `↑↓` form in the assembled child
comes from the unexpanded part of the input. -/
theorem RawBranch.bounded_current_iff_residual [DecidableEq Clock]
    {p : Predicate Clock Var} {B : MixedJ Clock Var} (hB : RawBranch p B)
    (Γ : MixedJ Clock Var) (S : ClockResetSet Clock)
    (c d : Clock) (m ℓ : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) :
    Predicate.bounded c d m ℓ kind I φ ∈
      (Section3.Judgement.conj B (.reset S Γ)).currentPredicates ↔
    Predicate.bounded c d m ℓ kind I φ ∈ Γ.currentPredicates := by
  change (_ ∈ B.currentPredicates ∨ _ ∈ Γ.currentPredicates) ↔ _
  exact or_iff_right (hB.no_current_bounded c d m ℓ kind I φ)

/-- The same origin fact for a singleton child with no residual context. -/
theorem RawBranch.no_bounded_current_under_reset [DecidableEq Clock]
    {p : Predicate Clock Var} {B : MixedJ Clock Var} (hB : RawBranch p B)
    (R : ClockResetSet Clock)
    (c d : Clock) (m ℓ : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) :
    Predicate.bounded c d m ℓ kind I φ ∉ (Section3.Judgement.reset R B).currentPredicates :=
  hB.no_current_bounded c d m ℓ kind I φ

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

private theorem guard_support {J : MixedJ Clock Var} {g : Section3.Guard Clock}
    (hg : g ∈ currentGuards J) : g.clock ∈ syntaxClocks J := by
  induction J with
  | clock c r a => have he : g = ⟨c,r,a⟩ := hg; subst g; exact rfl
  | conj J K ih ik =>
      rcases hg with hg | hg
      · exact Or.inl (ih hg)
      · exact Or.inr (ik hg)
  | reset R J ih => exact Or.inr (ih hg)
  | terminal | marker | predicate | next => cases hg

theorem construct_boundary_child_owned
    {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    (owned : OwnedPending J R W) (hNext : NextPrivate J) (required : Bool)
    (c d : Clock) (m ℓ : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (left right rest : List (Local Clock Var))
    (hsplit : owned.locals = left ++ .predicate (.bounded c d m (¬ₘ ℓ) kind I φ) :: right)
    (hselection : (left ++ right).Perm (if required then
      .predicate (.plain (timedFormula kind I φ)) :: .marker ℓ :: rest else .marker ℓ :: rest))
    (Γ : MixedJ Clock Var) (hΓ : Γ = prependCurrent (.marker ℓ)
      (foldCurrent (rest.map Local.toJudgement ++ owned.nextInputs.map Section3.Judgement.next)))
    (hc : Marker.imp ℓ m = Marker.open → c ∉ R.clocks) :
    ∃ child : OwnedPending (outsidePending owned.guards R (boundaryReplacementChild c m ℓ kind I φ Γ)) R W,
      child.guards = boundaryChildGuards c (Marker.imp ℓ m) owned.guards ∧
      child.locals = PendingCollection.collect (.predicate (.upper c m kind I φ) :: .marker ℓ :: .marker ℓ :: rest) ∧
      child.nextInputs = owned.nextInputs ∧
      currentGuards child.canonical = {g | g ∈ boundaryChildGuards c (Marker.imp ℓ m) owned.guards} ∧
      NextPrivate (outsidePending owned.guards R (boundaryReplacementChild c m ℓ kind I φ Γ)) := by
  apply construct_boundary_child_owned_core owned hNext required c d m ℓ kind I φ left right rest hsplit hselection Γ hΓ R owned.guards
  · exact fun _ hx => owned.covers_input (Or.inr hx)
  · intro g hg
    have hm : g ∈ currentGuards owned.canonical := by rw [canonical_currentGuards owned.shape]; exact hg
    exact owned.covers_input (Or.inl (Or.inr (guard_support hm)))
  · exact hc

@[simp] theorem boundaryChildGuards_set (c : Clock) (b : Marker) (G : List (Section3.Guard Clock)) :
    {g | g ∈ boundaryChildGuards c b G} =
      (if b = Marker.open then {⟨c,.gt,0⟩} else ∅) ∪ {g | g ∈ G} := by
  cases b <;> ext g <;> simp [boundaryChildGuards]

/-- Collected canonical children never increase old potential; required
replacement strictly decreases it. Optional replacement alone need not. -/
theorem boundary_child_weight_compare [DecidableEq Clock]
    {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    (owned : OwnedPending J R W) (required : Bool)
    (c d : Clock) (m ℓ : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (left right rest : List (Local Clock Var))
    (hsplit : owned.locals = left ++ .predicate (.bounded c d m (¬ₘ ℓ) kind I φ) :: right)
    (hselection : (left ++ right).Perm (if required then
      .predicate (.plain (timedFormula kind I φ)) :: .marker ℓ :: rest else .marker ℓ :: rest))
    (Γ : MixedJ Clock Var) (hΓ : Γ = prependCurrent (.marker ℓ)
      (foldCurrent (rest.map Local.toJudgement ++ owned.nextInputs.map Section3.Judgement.next)))
    (child : OwnedPending (outsidePending owned.guards R (boundaryReplacementChild c m ℓ kind I φ Γ)) R W) :
    pendingWeight child.canonical ≤ pendingWeight owned.canonical ∧
      (required = true → pendingWeight child.canonical < pendingWeight owned.canonical) := by
  cases required with
  | false =>
      have he := optional_boundary_child_weight owned c d m ℓ kind I φ left right rest hsplit hselection Γ hΓ
      exact ⟨child.regroup_nonincrease.trans_eq he,by intro h; cases h⟩
  | true =>
      have he := required_boundary_child_weight owned c d m ℓ kind I φ left right rest hsplit hselection Γ hΓ
      have hlt := lt_of_le_of_lt child.regroup_nonincrease he
      exact ⟨hlt.le,fun _ => hlt⟩

end STLTableau.Section4.Finiteness
