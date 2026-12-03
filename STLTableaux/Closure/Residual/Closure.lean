/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Rules.Catalogue.ClockedExpansion

/-!
# Transition forms and closures

Transition forms, syntactic subsumption, and closure for residual satisfaction.
A transition form has the six components of Definition 4.1.
-/

namespace STLTableau

open scoped STL

namespace Formula

variable {Var : Type*}

/-- Definition 4.10 for STL formulas. Negation does not increase
the measure; Boolean binary and temporal operators contribute two. This also
gives the stated equations for the derived `∨`, `R`, `◇`, and `□`
operators despite their definitional encoding in the core syntax. -/
def complexity : Formula Var → ℕ
  | .truth | .atom _ => 0
  | .neg φ => complexity φ
  | .and φ ψ | .until _ φ ψ => complexity φ + complexity ψ + 2

@[simp] theorem complexity_neg (φ : Formula Var) :
    complexity (¬ₛ φ) = complexity φ := rfl

@[simp] theorem complexity_and (φ ψ : Formula Var) :
    complexity (φ ∧ₛ ψ) = complexity φ + complexity ψ + 2 := rfl

@[simp] theorem complexity_or (φ ψ : Formula Var) :
    complexity (Formula.or φ ψ) = complexity φ + complexity ψ + 2 := by
  simp [Formula.or, complexity, Nat.add_comm]

@[simp] theorem complexity_until (I : TimeInterval) (φ ψ : Formula Var) :
    complexity (φ U[I] ψ) = complexity φ + complexity ψ + 2 := rfl

@[simp] theorem complexity_release (I : TimeInterval) (φ ψ : Formula Var) :
    complexity (φ R[I] ψ) = complexity φ + complexity ψ + 2 := by
  simp [Formula.release, complexity]

@[simp] theorem complexity_eventually (I : TimeInterval) (φ : Formula Var) :
    complexity (◇[I] φ) = complexity φ + 2 := by
  simp [Formula.eventually, complexity]

@[simp] theorem complexity_always (I : TimeInterval) (φ : Formula Var) :
    complexity (□[I] φ) = complexity φ + 2 := by
  simp [Formula.always]

end Formula

namespace IntervalPredicate

variable {Clock Var : Type*}

/-- Definition 4.10 for interval predicates. Clocked predicate
constructors contribute one beyond the complexity of their operand. -/
def complexity : IntervalPredicate Clock Var → ℕ
  | .plain φ => φ.complexity
  | .upper _ _ _ _ φ | .bounded _ _ _ _ _ _ φ => φ.complexity + 1

@[simp] theorem complexity_plain (φ : Formula Var) :
    complexity (.plain φ : IntervalPredicate Clock Var) = φ.complexity := rfl

@[simp] theorem complexity_upper (c : Clock) (b : Marker) (kind : TemporalKind)
    (I : BoundedTimeInterval) (φ : Formula Var) :
    complexity (.upper c b kind I φ) = φ.complexity + 1 := rfl

@[simp] theorem complexity_bounded (c d : Clock) (b q : Marker)
    (kind : TemporalKind) (I : BoundedTimeInterval) (φ : Formula Var) :
    complexity (.bounded c d b q kind I φ) = φ.complexity + 1 := rfl

end IntervalPredicate

namespace Judgement

variable {Clock Var : Type*}

/-- Interval predicates occurring in the current part of a branch. Resets do
not change the syntactic position; `next` cuts off the traversal. -/
def currentPredicates : Judgement Clock Var → Set (IntervalPredicate Clock Var)
  | .predicate p => {p}
  | .reset _ Ψ => currentPredicates Ψ
  | .conj Φ Ψ => currentPredicates Φ ∪ currentPredicates Ψ
  | .terminal | .clock _ _ _ | .leftMarker _ | .next _ => ∅

end Judgement

namespace ExpansionRule

variable {Clock Var : Type*}

/-- Lemma 4.11 as a property of one concrete expansion
rule. -/
def ComplexityReduced (R : ExpansionRule Clock Var) : Prop :=
  ∀ Ψ ∈ R.branches, ∀ q ∈ Ψ.currentPredicates,
    q.complexity < R.source.complexity

theorem plainAnd_complexityReduced (φ ψ : Formula Var) :
    (plainAnd (Clock := Clock) φ ψ).ComplexityReduced := by
  simp [ComplexityReduced, plainAnd, Judgement.currentPredicates]
  omega

theorem plainOr_complexityReduced (φ ψ : Formula Var) :
    (plainOr (Clock := Clock) φ ψ).ComplexityReduced := by
  simp [ComplexityReduced, plainOr, Judgement.currentPredicates]
  omega

theorem plainUntil_complexityReduced (φ ψ : Formula Var) :
    (plainUntil (Clock := Clock) φ ψ).ComplexityReduced := by
  simp [ComplexityReduced, plainUntil, Formula.untimedUntil,
    Judgement.currentPredicates]
  omega

theorem plainRelease_complexityReduced (φ ψ : Formula Var) :
    (plainRelease (Clock := Clock) φ ψ).ComplexityReduced := by
  simp [ComplexityReduced, plainRelease, Judgement.currentPredicates]
  omega

theorem openEventually_complexityReduced [DecidableEq Clock] (c : Clock)
    (I : BoundedTimeInterval) (φ : Formula Var) :
    (openEventually c I φ).ComplexityReduced := by
  simp [ComplexityReduced, openEventually, Judgement.currentPredicates]

theorem openAlways_complexityReduced [DecidableEq Clock] (c : Clock)
    (I : BoundedTimeInterval) (φ : Formula Var) :
    (openAlways c I φ).ComplexityReduced := by
  simp [ComplexityReduced, openAlways, Judgement.currentPredicates]

theorem upperAlways_complexityReduced [DecidableEq Clock] (c d : Clock)
    (b : Marker) (I : BoundedTimeInterval) (φ : Formula Var) :
    (upperAlways c d b I φ).ComplexityReduced := by
  simp [ComplexityReduced, upperAlways, upperAlways_defer, upperAlways_check,
    Judgement.currentPredicates]

theorem boundedAlways_complexityReduced [DecidableEq Clock] (c d : Clock)
    (b q : Marker) (I : BoundedTimeInterval) (φ : Formula Var) :
    (boundedAlways c d b q I φ).ComplexityReduced := by
  simp [ComplexityReduced, boundedAlways, boundedAlways_defer, boundedAlways_check,
    boundedAlways_finish, Judgement.currentPredicates]

theorem boundedEventually_complexityReduced [DecidableEq Clock] (c d : Clock)
    (b q : Marker) (I : BoundedTimeInterval) (φ : Formula Var) :
    (boundedEventually c d b q I φ).ComplexityReduced := by
  simp [ComplexityReduced, boundedEventually, boundedEventually_defer,
    boundedEventually_check, boundedEventually_finish, Judgement.currentPredicates]

theorem upperEventually_complexityReduced [DecidableEq Clock] (c d : Clock)
    (b : Marker) (I : BoundedTimeInterval) (φ : Formula Var) :
    (upperEventually c d b I φ).ComplexityReduced := by
  classical
  by_cases h : I.lower = 0
  · simp [ComplexityReduced, upperEventually, h, upperEventually_defer,
      Judgement.currentPredicates]
  · simp [ComplexityReduced, upperEventually, h, upperEventually_defer,
      upperEventually_check, Judgement.currentPredicates]

end ExpansionRule

/-- A clock constraint occurring in the `C` component of a state form. -/
structure ClockConstraint (Clock : Type*) where
  clock : Clock
  relation : ClockRelation
  value : NNReal

namespace ClockConstraint

variable {Clock Var : Type*}

/-- Interpret a clock constraint at a valuation. -/
def Satisfies (α : ClockValuation Clock) (g : ClockConstraint Clock) : Prop :=
  g.relation.Holds (α g.clock) g.value

/-- The judgement denoted by a clock constraint. -/
def judgement (g : ClockConstraint Clock) : Judgement Clock Var :=
  .clock g.clock g.relation g.value

end ClockConstraint

namespace Judgement

variable {Clock Var : Type*}

/-- Judgements allowed in the local component `L` of a state form. -/
def IsLocal : Judgement Clock Var → Prop
  | .terminal | .leftMarker _ | .predicate _ => True
  | _ => False

end Judgement

/-- A state form `C, Λ.L`.  The set representation makes exchange,
contraction, and associativity of conjunction structural rather than lemmas
about a chosen binary-conjunction tree. -/
structure StateForm (Clock Var : Type*) where
  constraints : Set (ClockConstraint Clock)
  constraints_finite : constraints.Finite
  resets : ClockResetSet Clock
  locals : Set (Judgement Clock Var)
  locals_finite : locals.Finite
  locals_are_local : ∀ Ψ ∈ locals, Ψ.IsLocal

namespace StateForm

variable {Clock Var : Type*}

/-- Number of finite syntactic components of a state form. -/
noncomputable def componentCount (S : StateForm Clock Var) : ℕ :=
  S.constraints.ncard + S.resets.clocks.ncard + S.locals.ncard

/-- Componentwise union of state forms. Reset union is left-biased;
semantic uses require consistency, as in Proposition 3.9. -/
def union (S T : StateForm Clock Var) : StateForm Clock Var where
  constraints := S.constraints ∪ T.constraints
  constraints_finite := S.constraints_finite.union T.constraints_finite
  resets := S.resets.union T.resets
  locals := S.locals ∪ T.locals
  locals_finite := S.locals_finite.union T.locals_finite
  locals_are_local := by
    intro Ψ hΨ
    exact hΨ.elim (S.locals_are_local Ψ) (T.locals_are_local Ψ)

@[simp] theorem constraints_union (S T : StateForm Clock Var) :
    (S.union T).constraints = S.constraints ∪ T.constraints := rfl

@[simp] theorem resets_union (S T : StateForm Clock Var) :
    (S.union T).resets = S.resets.union T.resets := rfl

@[simp] theorem locals_union (S T : StateForm Clock Var) :
    (S.union T).locals = S.locals ∪ T.locals := rfl

/-- Satisfaction of `C, Λ.L` at one partition position. -/
def Satisfies (S : StateForm Clock Var) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P) : Prop :=
  (∀ g ∈ S.constraints, g.Satisfies α) ∧
    ∀ Ψ ∈ S.locals, (σ, P, S.resets.apply α, k) ⊨ⱼ Ψ

def NonPredicateSatisfies (S : StateForm Clock Var) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P) : Prop :=
  (∀ g ∈ S.constraints, g.Satisfies α) ∧
    ∀ Ψ ∈ S.locals, Judgement.NonPredicateSatisfies σ P (S.resets.apply α) k Ψ

/-- Clocks whose incoming values can affect satisfaction of a state form.
Reset-bound occurrences are not free. -/
def freeClocks (S : StateForm Clock Var) : Set Clock :=
  (ClockConstraint.clock '' S.constraints) ∪
    (⋃ Ψ ∈ S.locals, Ψ.freeClocks \ S.resets.clocks)

/-- State-form satisfaction depends only on its free clocks. -/
theorem satisfies_congr_of_agree (S : StateForm Clock Var)
    {α β : ClockValuation Clock} (h : ∀ c ∈ S.freeClocks, α c = β c)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (k : Judgement.Position P) :
    S.Satisfies σ P α k ↔ S.Satisfies σ P β k := by
  have forward : ∀ {γ δ : ClockValuation Clock},
      (∀ c ∈ S.freeClocks, γ c = δ c) →
      S.Satisfies σ P γ k → S.Satisfies σ P δ k := by
    intro γ δ hagree hs
    refine ⟨?_, ?_⟩
    · intro g hg
      simpa [ClockConstraint.Satisfies, hagree g.clock
        (Or.inl ⟨g, hg, rfl⟩)] using hs.1 g hg
    · intro Ψ hΨ
      apply (Judgement.satisfies_congr_of_agree (σ := σ) (P := P) (k := k) ?_).1
        (hs.2 Ψ hΨ)
      intro c hc
      cases hr : S.resets.value c with
      | some a => simp [ClockResetSet.apply, hr]
      | none =>
          have hcn : c ∉ S.resets.clocks := by
            rintro ⟨a, ha⟩
            rw [hr] at ha
            cases ha
          unfold ClockResetSet.apply
          rw [hr]
          exact hagree c (Or.inr (Set.mem_iUnion.2 ⟨Ψ,
            Set.mem_iUnion.2 ⟨hΨ, ⟨hc, hcn⟩⟩⟩))
  exact ⟨forward h, forward (fun c hc => (h c hc).symm)⟩

theorem nonPredicateSatisfies_congr_of_agree (S : StateForm Clock Var)
    {α β : ClockValuation Clock} (h : ∀ c ∈ S.freeClocks, α c = β c)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (k : Judgement.Position P) :
    S.NonPredicateSatisfies σ P α k ↔ S.NonPredicateSatisfies σ P β k := by
  have forward : ∀ {γ δ : ClockValuation Clock},
      (∀ c ∈ S.freeClocks, γ c = δ c) →
      S.NonPredicateSatisfies σ P γ k → S.NonPredicateSatisfies σ P δ k := by
    intro γ δ hagree hs
    refine ⟨?_, ?_⟩
    · intro g hg
      simpa [ClockConstraint.Satisfies, hagree g.clock
        (Or.inl ⟨g, hg, rfl⟩)] using hs.1 g hg
    · intro Ψ hΨ
      apply (Judgement.nonPredicateSatisfies_congr_of_agree (σ := σ) (P := P) (k := k) ?_).1
        (hs.2 Ψ hΨ)
      intro c hc
      cases hr : S.resets.value c with
      | some a => simp [ClockResetSet.apply, hr]
      | none =>
          have hcn : c ∉ S.resets.clocks := by
            rintro ⟨a, ha⟩
            rw [hr] at ha
            cases ha
          unfold ClockResetSet.apply
          rw [hr]
          exact hagree c (Or.inr (Set.mem_iUnion.2 ⟨Ψ,
            Set.mem_iUnion.2 ⟨hΨ, ⟨hc, hcn⟩⟩⟩))
  exact ⟨forward h, forward (fun c hc => (h c hc).symm)⟩

/-- Extensionality of state forms; locality proofs are proof-irrelevant. -/
theorem ext {S₁ S₂ : StateForm Clock Var}
    (hC : S₁.constraints = S₂.constraints)
    (hΛ : S₁.resets = S₂.resets) (hL : S₁.locals = S₂.locals) : S₁ = S₂ := by
  cases S₁
  cases S₂
  simp_all

end StateForm

/-- Transition form with a current state and an optional next state. -/
structure TransitionForm (Clock Var : Type*) where
  current : StateForm Clock Var
  nextPart : Option (StateForm Clock Var)

namespace TransitionForm

variable {Clock Var : Type*}

/-- Number of finite syntactic components of a transition form. The extra
one distinguishes an existing next component from `none`. -/
noncomputable def componentCount (Φ : TransitionForm Clock Var) : ℕ :=
  Φ.current.componentCount + match Φ.nextPart with
    | none => 0
    | some N => N.componentCount + 1

/-- Merge optional next components, treating an absent next part as the
identity. -/
def unionNext : Option (StateForm Clock Var) → Option (StateForm Clock Var) →
    Option (StateForm Clock Var)
  | none, N | N, none => N
  | some S, some T => some (S.union T)

/-- The transition form constructed in the proof of Lemma 4.13:
all six corresponding components are united. -/
def union (Φ Ψ : TransitionForm Clock Var) : TransitionForm Clock Var where
  current := Φ.current.union Ψ.current
  nextPart := unionNext Φ.nextPart Ψ.nextPart

@[simp] theorem current_union (Φ Ψ : TransitionForm Clock Var) :
    (Φ.union Ψ).current = Φ.current.union Ψ.current := rfl

@[simp] theorem nextPart_union (Φ Ψ : TransitionForm Clock Var) :
    (Φ.union Ψ).nextPart = unionNext Φ.nextPart Ψ.nextPart := rfl

/-- Satisfaction of `C, Λ.(L, X(C', Λ'.L'))`. -/
def Satisfies (Φ : TransitionForm Clock Var) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P) : Prop :=
  (∀ g ∈ Φ.current.constraints, g.Satisfies α) ∧
  (∀ Ψ ∈ Φ.current.locals,
    (σ, P, Φ.current.resets.apply α, k) ⊨ⱼ Ψ) ∧
  match Φ.nextPart with
  | none => True
  | some N =>
      if h : k.1 < P.size then
        let β := ClockResetSet.elapse (Φ.current.resets.apply α)
          (Judgement.duration P ⟨k.1, h⟩)
        N.Satisfies σ P β ⟨k.1 + 1, by omega⟩
      else False

def NonPredicateSatisfies (Φ : TransitionForm Clock Var) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P) : Prop :=
  (∀ g ∈ Φ.current.constraints, g.Satisfies α) ∧
  (∀ Ψ ∈ Φ.current.locals,
    Judgement.NonPredicateSatisfies σ P (Φ.current.resets.apply α) k Ψ) ∧
  match Φ.nextPart with
  | none => True
  | some N =>
      if h : k.1 < P.size then
        let β := ClockResetSet.elapse (Φ.current.resets.apply α)
          (Judgement.duration P ⟨k.1, h⟩)
        N.NonPredicateSatisfies σ P β ⟨k.1 + 1, by omega⟩
      else False

/-- A state form is a transition form with an empty next part. -/
def ofState (S : StateForm Clock Var) : TransitionForm Clock Var :=
  ⟨S, none⟩

@[simp] theorem satisfies_ofState (S : StateForm Clock Var) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P) :
    (ofState S).Satisfies σ P α k ↔ S.Satisfies σ P α k := by
  simp [ofState, TransitionForm.Satisfies, StateForm.Satisfies]

end TransitionForm

namespace ClockResetSet

variable {Clock : Type*}

/-- Inclusion of reset graphs; in particular, common clocks have the same
assigned value.  This is the `Λ₁ ⊆ Λ₂` used in syntactic subsumption. -/
def Subset (Λ₁ Λ₂ : ClockResetSet Clock) : Prop :=
  ∀ c a, Λ₁.value c = some a → Λ₂.value c = some a

@[refl] theorem subset_refl (Λ : ClockResetSet Clock) : Λ.Subset Λ := by
  intro c a h
  exact h

theorem Subset.trans {Λ₁ Λ₂ Λ₃ : ClockResetSet Clock}
    (h₁₂ : Λ₁.Subset Λ₂) (h₂₃ : Λ₂.Subset Λ₃) : Λ₁.Subset Λ₃ := by
  intro c a h
  exact h₂₃ c a (h₁₂ c a h)

theorem Subset.antisymm {Λ₁ Λ₂ : ClockResetSet Clock}
    (h₁₂ : Λ₁.Subset Λ₂) (h₂₁ : Λ₂.Subset Λ₁) : Λ₁ = Λ₂ := by
  cases Λ₁ with
  | mk value₁ finite₁ =>
      cases Λ₂ with
      | mk value₂ finite₂ =>
          change (∀ c a, value₁ c = some a → value₂ c = some a) at h₁₂
          change (∀ c a, value₂ c = some a → value₁ c = some a) at h₂₁
          have hv : value₁ = value₂ := by
            funext c
            cases h₁ : value₁ c with
            | none =>
                cases h₂ : value₂ c with
                | none => rfl
                | some a =>
                    have ha := h₂₁ c a h₂
                    rw [h₁] at ha
                    cases ha
            | some a => exact (h₁₂ c a h₁).symm
          subst value₂
          rfl

theorem subset_union_left (Λ₁ Λ₂ : ClockResetSet Clock) :
    Λ₁.Subset (Λ₁.union Λ₂) := by
  intro c a h
  simp [union, h]

theorem subset_union_right (Λ₁ Λ₂ : ClockResetSet Clock)
    (hcon : Λ₁.Consistent Λ₂) : Λ₂.Subset (Λ₁.union Λ₂) := by
  intro c b h₂
  cases h₁ : Λ₁.value c with
  | none =>
      change (match Λ₁.value c with
        | some a => some a
        | none => Λ₂.value c) = some b
      rw [h₁]
      exact h₂
  | some a =>
      have hab := hcon c a b h₁ h₂
      change (match Λ₁.value c with
        | some a => some a
        | none => Λ₂.value c) = some b
      rw [h₁, hab]

theorem clocks_union (Λ₁ Λ₂ : ClockResetSet Clock) :
    (Λ₁.union Λ₂).clocks = Λ₁.clocks ∪ Λ₂.clocks := by
  ext c
  constructor
  · rintro ⟨a, ha⟩
    cases h₁ : Λ₁.value c with
    | some b => exact Or.inl ⟨b, h₁⟩
    | none =>
        right
        refine ⟨a, ?_⟩
        change (match Λ₁.value c with
          | some a => some a
          | none => Λ₂.value c) = some a at ha
        rw [h₁] at ha
        exact ha
  · rintro (hc | hc)
    · obtain ⟨a, ha⟩ := hc
      refine ⟨a, ?_⟩
      change (match Λ₁.value c with
        | some a => some a
        | none => Λ₂.value c) = some a
      rw [ha]
    · obtain ⟨a, ha⟩ := hc
      cases h₁ : Λ₁.value c with
      | some b =>
          refine ⟨b, ?_⟩
          change (match Λ₁.value c with
            | some a => some a
            | none => Λ₂.value c) = some b
          rw [h₁]
      | none =>
          refine ⟨a, ?_⟩
          change (match Λ₁.value c with
            | some a => some a
            | none => Λ₂.value c) = some a
          rw [h₁]
          exact ha

theorem clocks_mono {Λ₁ Λ₂ : ClockResetSet Clock} (h : Λ₁.Subset Λ₂) :
    Λ₁.clocks ⊆ Λ₂.clocks := by
  rintro c ⟨a, ha⟩
  exact ⟨a, h c a ha⟩

/-- Extending a reset set changes only clocks in the graph difference. -/
theorem apply_eq_of_subset_of_not_extra {Λ₁ Λ₂ : ClockResetSet Clock}
    (hsub : Λ₁.Subset Λ₂) (α : ClockValuation Clock) {c : Clock}
    (hc : c ∉ Λ₂.clocks \ Λ₁.clocks) :
    Λ₂.apply α c = Λ₁.apply α c := by
  cases h₁ : Λ₁.value c with
  | some a =>
      have h₂ := hsub c a h₁
      simp [apply, h₁, h₂]
  | none =>
      cases h₂ : Λ₂.value c with
      | none => simp [apply, h₁, h₂]
      | some a =>
          exfalso
          apply hc
          constructor
          · exact ⟨a, h₂⟩
          · rintro ⟨b, hb⟩
            rw [h₁] at hb
            cases hb

/-- Applying one reset set preserves equality at a clock whenever either the
reset supplies its value or the incoming valuations agree there. -/
theorem apply_eq_apply_of_agree_outside (Λ : ClockResetSet Clock)
    (α β : ClockValuation Clock) (c : Clock)
    (hagree : c ∉ Λ.clocks → α c = β c) :
    Λ.apply α c = Λ.apply β c := by
  cases h : Λ.value c with
  | some a => simp [apply, h]
  | none =>
      simp only [apply, h]
      apply hagree
      rintro ⟨a, ha⟩
      rw [h] at ha
      cases ha

end ClockResetSet

variable {Clock Var : Type*}

namespace TransitionForm

/-- Free clocks in the body under the outer reset of a transition form:
`fvar(Λ.(L, X(C′, Λ′.L′)))` from Definition 4.3. -/
def bodyFreeClocks (Φ : TransitionForm Clock Var) : Set Clock :=
  ((⋃ Ψ ∈ Φ.current.locals, Ψ.freeClocks) ∪
    match Φ.nextPart with
    | none => ∅
    | some N => N.freeClocks) \ Φ.current.resets.clocks

end TransitionForm

/-- Residual form of Definition 4.3 (syntactic subsumption). If the source
has a next component, the target must also have one. -/
structure SyntacticallySubsumed (Y : Set Clock)
    (Φ₁ Φ₂ : TransitionForm Clock Var) : Prop where
  requiredResets : Y ⊆ Φ₁.current.resets.clocks
  currentConstraints : Φ₁.current.constraints ⊆ Φ₂.current.constraints
  currentResets : Φ₁.current.resets.Subset Φ₂.current.resets
  currentLocals : Φ₁.current.locals ⊆ Φ₂.current.locals
  nextShape : Φ₁.nextPart.isSome = true → Φ₂.nextPart.isSome = true
  nextConstraints : ∀ N₁ N₂, Φ₁.nextPart = some N₁ → Φ₂.nextPart = some N₂ →
    N₁.constraints ⊆ N₂.constraints
  nextResets : ∀ N₁ N₂, Φ₁.nextPart = some N₁ → Φ₂.nextPart = some N₂ →
    N₁.resets.Subset N₂.resets
  nextLocals : ∀ N₁ N₂, Φ₁.nextPart = some N₁ → Φ₂.nextPart = some N₂ →
    N₁.locals ⊆ N₂.locals
  outerFresh : Disjoint
    (Φ₂.current.resets.clocks \ Φ₁.current.resets.clocks)
    Φ₁.bodyFreeClocks
  nextFresh : ∀ N₁ N₂, Φ₁.nextPart = some N₁ → Φ₂.nextPart = some N₂ →
    Disjoint (N₂.resets.clocks \ N₁.resets.clocks)
      (⋃ Ψ ∈ N₁.locals, Ψ.freeClocks \ N₁.resets.clocks)

/-- Syntactic subsumption with required reset clocks `Y`. -/
scoped[STL] notation:50 Φ₁ " ⊑[" Y "] " Φ₂ =>
  STLTableau.SyntacticallySubsumed Y Φ₁ Φ₂

/-- Syntactic subsumption with an empty set of required reset clocks. -/
scoped[STL] notation:50 Φ₁ " ⊑ " Φ₂ =>
  STLTableau.SyntacticallySubsumed (∅ : Set _) Φ₁ Φ₂

open scoped STL

theorem StateForm.componentCount_le
    {S₁ S₂ : StateForm Clock Var}
    (hC : S₁.constraints ⊆ S₂.constraints)
    (hΛ : S₁.resets.Subset S₂.resets)
    (hL : S₁.locals ⊆ S₂.locals) :
    S₁.componentCount ≤ S₂.componentCount := by
  have hCf := Set.ncard_le_ncard hC S₂.constraints_finite
  have hΛf : S₂.resets.clocks.Finite := by
    simpa [ClockResetSet.clocks] using S₂.resets.finite_domain
  have hΛc := Set.ncard_le_ncard (ClockResetSet.clocks_mono hΛ) hΛf
  have hLf := Set.ncard_le_ncard hL S₂.locals_finite
  simp only [StateForm.componentCount]
  omega

theorem SyntacticallySubsumed.componentCount_le
    {Y : Set Clock} {Φ₁ Φ₂ : TransitionForm Clock Var}
    (h : Φ₁ ⊑[Y] Φ₂) : Φ₁.componentCount ≤ Φ₂.componentCount := by
  have hcurrent := StateForm.componentCount_le
    h.currentConstraints h.currentResets h.currentLocals
  cases h₁ : Φ₁.nextPart with
  | none =>
      cases h₂ : Φ₂.nextPart <;>
        simp [TransitionForm.componentCount, h₁, h₂] <;> omega
  | some N₁ =>
      have hsome₂ : Φ₂.nextPart.isSome = true :=
        h.nextShape (by simp [h₁])
      obtain ⟨N₂, h₂⟩ := Option.isSome_iff_exists.mp hsome₂
      have hnext := StateForm.componentCount_le
        (h.nextConstraints N₁ N₂ h₁ h₂)
        (h.nextResets N₁ N₂ h₁ h₂)
        (h.nextLocals N₁ N₂ h₁ h₂)
      simp [TransitionForm.componentCount, h₁, h₂]
      omega

theorem ClockResetSet.eq_of_subset_of_clocks_eq
    {Λ₁ Λ₂ : ClockResetSet Clock} (hsub : Λ₁.Subset Λ₂)
    (hclocks : Λ₁.clocks = Λ₂.clocks) : Λ₁ = Λ₂ := by
  cases Λ₁ with
  | mk value₁ finite₁ =>
      cases Λ₂ with
      | mk value₂ finite₂ =>
          congr 1
          funext c
          cases h₁ : value₁ c with
          | some a =>
              exact (hsub c a h₁).symm
          | none =>
              cases h₂ : value₂ c with
              | none => rfl
              | some a =>
                  exfalso
                  have hc₂ : c ∈ (ClockResetSet.mk value₂ finite₂).clocks := ⟨a, h₂⟩
                  have hc₁ : c ∈ (ClockResetSet.mk value₁ finite₁).clocks := by
                    rw [hclocks]
                    exact hc₂
                  obtain ⟨b, hb⟩ := hc₁
                  change value₁ c = some b at hb
                  rw [h₁] at hb
                  cases hb

theorem StateForm.eq_of_componentCount_eq
    {S₁ S₂ : StateForm Clock Var}
    (hC : S₁.constraints ⊆ S₂.constraints)
    (hΛ : S₁.resets.Subset S₂.resets)
    (hL : S₁.locals ⊆ S₂.locals)
    (hcount : S₁.componentCount = S₂.componentCount) : S₁ = S₂ := by
  have hCf := Set.ncard_le_ncard hC S₂.constraints_finite
  have hΛ₂f : S₂.resets.clocks.Finite := by
    simpa [ClockResetSet.clocks] using S₂.resets.finite_domain
  have hΛc := Set.ncard_le_ncard (ClockResetSet.clocks_mono hΛ) hΛ₂f
  have hLf := Set.ncard_le_ncard hL S₂.locals_finite
  have hCcard : S₁.constraints.ncard = S₂.constraints.ncard := by
    simp only [StateForm.componentCount] at hcount
    omega
  have hΛcard : S₁.resets.clocks.ncard = S₂.resets.clocks.ncard := by
    simp only [StateForm.componentCount] at hcount
    omega
  have hLcard : S₁.locals.ncard = S₂.locals.ncard := by
    simp only [StateForm.componentCount] at hcount
    omega
  have hCeq := Set.eq_of_subset_of_ncard_le hC hCcard.ge S₂.constraints_finite
  have hΛeqClocks := Set.eq_of_subset_of_ncard_le
    (ClockResetSet.clocks_mono hΛ) hΛcard.ge hΛ₂f
  have hΛeq := ClockResetSet.eq_of_subset_of_clocks_eq hΛ hΛeqClocks
  have hLeq := Set.eq_of_subset_of_ncard_le hL hLcard.ge S₂.locals_finite
  exact StateForm.ext hCeq hΛeq hLeq

theorem SyntacticallySubsumed.eq_of_componentCount_eq
    {Y : Set Clock} {Φ₁ Φ₂ : TransitionForm Clock Var}
    (h : Φ₁ ⊑[Y] Φ₂) (hcount : Φ₁.componentCount = Φ₂.componentCount) :
    Φ₁ = Φ₂ := by
  have hcurrentLe := StateForm.componentCount_le
    h.currentConstraints h.currentResets h.currentLocals
  cases h₁ : Φ₁.nextPart with
  | none =>
      cases h₂ : Φ₂.nextPart with
      | none =>
          have hc : Φ₁.current.componentCount = Φ₂.current.componentCount := by
            simpa [TransitionForm.componentCount, h₁, h₂] using hcount
          have := StateForm.eq_of_componentCount_eq
            h.currentConstraints h.currentResets h.currentLocals hc
          cases Φ₁
          cases Φ₂
          simp_all
      | some N₂ =>
          have hpos : 0 < N₂.componentCount + 1 := by omega
          simp [TransitionForm.componentCount, h₁, h₂] at hcount
          omega
  | some N₁ =>
      have hsome₂ := h.nextShape (by simp [h₁])
      obtain ⟨N₂, h₂⟩ := Option.isSome_iff_exists.mp hsome₂
      have hnextLe := StateForm.componentCount_le
        (h.nextConstraints N₁ N₂ h₁ h₂)
        (h.nextResets N₁ N₂ h₁ h₂)
        (h.nextLocals N₁ N₂ h₁ h₂)
      have hc : Φ₁.current.componentCount = Φ₂.current.componentCount := by
        simp [TransitionForm.componentCount, h₁, h₂] at hcount
        omega
      have hn : N₁.componentCount = N₂.componentCount := by
        simp [TransitionForm.componentCount, h₁, h₂] at hcount
        omega
      have hcurrentEq := StateForm.eq_of_componentCount_eq
        h.currentConstraints h.currentResets h.currentLocals hc
      have hnextEq := StateForm.eq_of_componentCount_eq
        (h.nextConstraints N₁ N₂ h₁ h₂)
        (h.nextResets N₁ N₂ h₁ h₂)
        (h.nextLocals N₁ N₂ h₁ h₂) hn
      cases Φ₁
      cases Φ₂
      simp_all

/-- Free clocks are monotone under a fresh state-form extension. -/
theorem StateForm.freeClocks_mono
    {S₁ S₂ : StateForm Clock Var}
    (hC : S₁.constraints ⊆ S₂.constraints)
    (_hΛ : S₁.resets.Subset S₂.resets)
    (hL : S₁.locals ⊆ S₂.locals)
    (hfresh : Disjoint (S₂.resets.clocks \ S₁.resets.clocks)
      (⋃ Ψ ∈ S₁.locals, Ψ.freeClocks \ S₁.resets.clocks)) :
    S₁.freeClocks ⊆ S₂.freeClocks := by
  intro c hc
  rcases hc with hc | hc
  · obtain ⟨g, hg, rfl⟩ := hc
    exact Or.inl ⟨g, hC hg, rfl⟩
  · obtain ⟨Ψ, hΨ, hc, hc₁⟩ := Set.mem_iUnion₂.1 hc
    have hc₂ : c ∉ S₂.resets.clocks := by
      intro hc₂
      exact Set.disjoint_left.1 hfresh ⟨hc₂, hc₁⟩
        (Set.mem_iUnion₂.2 ⟨Ψ, hΨ, ⟨hc, hc₁⟩⟩)
    exact Or.inr (Set.mem_iUnion₂.2 ⟨Ψ, hL hΨ, ⟨hc, hc₂⟩⟩)

theorem syntacticallySubsumed_refl (Y : Set Clock) (Φ : TransitionForm Clock Var)
    (hY : Y ⊆ Φ.current.resets.clocks) : Φ ⊑[Y] Φ := by
  refine ⟨hY, fun _ h => h, ClockResetSet.subset_refl _, fun _ h => h, fun h => h,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro N₁ N₂ h₁ h₂
    rw [h₁] at h₂
    cases h₂
    exact fun _ h => h
  · intro N₁ N₂ h₁ h₂
    rw [h₁] at h₂
    cases h₂
    exact ClockResetSet.subset_refl _
  · intro N₁ N₂ h₁ h₂
    rw [h₁] at h₂
    cases h₂
    exact fun _ h => h
  · simp
  · intro N₁ N₂ h₁ h₂
    rw [h₁] at h₂
    cases h₂
    simp

/-- Lemma C.13: subsumption preserves free clocks in the
body beneath the outer reset. -/
theorem SyntacticallySubsumed.bodyFreeClocks_mono
    {Y : Set Clock} {Φ₁ Φ₂ : TransitionForm Clock Var}
    (h : Φ₁ ⊑[Y] Φ₂) : Φ₁.bodyFreeClocks ⊆ Φ₂.bodyFreeClocks := by
  intro c hc
  obtain ⟨hc, hc₁⟩ := hc
  have hc₂ : c ∉ Φ₂.current.resets.clocks := by
    intro hc₂
    exact Set.disjoint_left.1 h.outerFresh ⟨hc₂, hc₁⟩ ⟨hc, hc₁⟩
  refine ⟨?_, hc₂⟩
  rcases hc with hc | hc
  · left
    obtain ⟨Ψ, hΨ, hc⟩ := Set.mem_iUnion₂.1 hc
    exact Set.mem_iUnion₂.2 ⟨Ψ, h.currentLocals hΨ, hc⟩
  · right
    cases h₁ : Φ₁.nextPart with
    | none => simp [h₁] at hc
    | some N₁ =>
      have hsome₂ : Φ₂.nextPart.isSome = true := by
        exact h.nextShape (by simp [h₁])
      obtain ⟨N₂, h₂⟩ := Option.isSome_iff_exists.mp hsome₂
      have hmono : N₁.freeClocks ⊆ N₂.freeClocks :=
        StateForm.freeClocks_mono
          (h.nextConstraints N₁ N₂ h₁ h₂)
          (h.nextResets N₁ N₂ h₁ h₂)
          (h.nextLocals N₁ N₂ h₁ h₂)
          (h.nextFresh N₁ N₂ h₁ h₂)
      simpa [h₂] using hmono (by simpa [h₁] using hc)

/-- Transitivity part of Proposition C.14. -/
theorem SyntacticallySubsumed.trans
    {Y Z : Set Clock} {Φ₁ Φ₂ Φ₃ : TransitionForm Clock Var}
    (h₁₂ : Φ₁ ⊑[Y] Φ₂) (h₂₃ : Φ₂ ⊑[Z] Φ₃) : Φ₁ ⊑[Y] Φ₃ := by
  refine
    { requiredResets := h₁₂.requiredResets
      currentConstraints := h₁₂.currentConstraints.trans h₂₃.currentConstraints
      currentResets := h₁₂.currentResets.trans h₂₃.currentResets
      currentLocals := h₁₂.currentLocals.trans h₂₃.currentLocals
      nextShape := fun h => h₂₃.nextShape (h₁₂.nextShape h)
      nextConstraints := ?_
      nextResets := ?_
      nextLocals := ?_
      outerFresh := ?_
      nextFresh := ?_ }
  · intro N₁ N₃ h₁ h₃
    have hsome₂ : Φ₂.nextPart.isSome = true := by
      exact h₁₂.nextShape (by simp [h₁])
    obtain ⟨N₂, h₂⟩ := Option.isSome_iff_exists.mp hsome₂
    exact (h₁₂.nextConstraints N₁ N₂ h₁ h₂).trans
      (h₂₃.nextConstraints N₂ N₃ h₂ h₃)
  · intro N₁ N₃ h₁ h₃
    have hsome₂ : Φ₂.nextPart.isSome = true := by
      exact h₁₂.nextShape (by simp [h₁])
    obtain ⟨N₂, h₂⟩ := Option.isSome_iff_exists.mp hsome₂
    exact (h₁₂.nextResets N₁ N₂ h₁ h₂).trans
      (h₂₃.nextResets N₂ N₃ h₂ h₃)
  · intro N₁ N₃ h₁ h₃
    have hsome₂ : Φ₂.nextPart.isSome = true := by
      exact h₁₂.nextShape (by simp [h₁])
    obtain ⟨N₂, h₂⟩ := Option.isSome_iff_exists.mp hsome₂
    exact (h₁₂.nextLocals N₁ N₂ h₁ h₂).trans
      (h₂₃.nextLocals N₂ N₃ h₂ h₃)
  · rw [Set.disjoint_left]
    intro c hc₃₁ hfree₁
    by_cases hc₂ : c ∈ Φ₂.current.resets.clocks
    · exact Set.disjoint_left.1 h₁₂.outerFresh ⟨hc₂, hc₃₁.2⟩ hfree₁
    · exact Set.disjoint_left.1 h₂₃.outerFresh ⟨hc₃₁.1, hc₂⟩
        (h₁₂.bodyFreeClocks_mono hfree₁)
  · intro N₁ N₃ h₁ h₃
    have hsome₂ : Φ₂.nextPart.isSome = true := by
      exact h₁₂.nextShape (by simp [h₁])
    obtain ⟨N₂, h₂⟩ := Option.isSome_iff_exists.mp hsome₂
    rw [Set.disjoint_left]
    intro c hc₃₁ hfree₁
    by_cases hc₂ : c ∈ N₂.resets.clocks
    · exact Set.disjoint_left.1 (h₁₂.nextFresh N₁ N₂ h₁ h₂)
        ⟨hc₂, hc₃₁.2⟩ hfree₁
    · apply Set.disjoint_left.1 (h₂₃.nextFresh N₂ N₃ h₂ h₃)
        ⟨hc₃₁.1, hc₂⟩
      obtain ⟨Ψ, hΨ, hc, _⟩ := Set.mem_iUnion₂.1 hfree₁
      exact Set.mem_iUnion₂.2 ⟨Ψ, h₁₂.nextLocals N₁ N₂ h₁ h₂ hΨ, ⟨hc, hc₂⟩⟩

/-- Antisymmetry part of Proposition C.14. -/
theorem SyntacticallySubsumed.antisymm
    {Φ₁ Φ₂ : TransitionForm Clock Var}
    (h₁₂ : Φ₁ ⊑ Φ₂) (h₂₁ : Φ₂ ⊑ Φ₁) : Φ₁ = Φ₂ := by
  have hcurrent : Φ₁.current = Φ₂.current := StateForm.ext
    (Set.Subset.antisymm h₁₂.currentConstraints h₂₁.currentConstraints)
    (h₁₂.currentResets.antisymm h₂₁.currentResets)
    (Set.Subset.antisymm h₁₂.currentLocals h₂₁.currentLocals)
  have hnext : Φ₁.nextPart = Φ₂.nextPart := by
    cases h₁ : Φ₁.nextPart with
    | none =>
        cases h₂ : Φ₂.nextPart with
        | none => rfl
        | some N₂ =>
            have hs : False := by
              have := h₂₁.nextShape (by simp [h₂])
              simp [h₁] at this
            exact hs.elim
    | some N₁ =>
        have hsome₂ : Φ₂.nextPart.isSome = true := by
          exact h₁₂.nextShape (by simp [h₁])
        obtain ⟨N₂, h₂⟩ := Option.isSome_iff_exists.mp hsome₂
        rw [h₂]
        congr 1
        apply StateForm.ext
        · exact Set.Subset.antisymm
            (h₁₂.nextConstraints N₁ N₂ h₁ h₂)
            (h₂₁.nextConstraints N₂ N₁ h₂ h₁)
        · exact (h₁₂.nextResets N₁ N₂ h₁ h₂).antisymm
            (h₂₁.nextResets N₂ N₁ h₂ h₁)
        · exact Set.Subset.antisymm
            (h₁₂.nextLocals N₁ N₂ h₁ h₂)
            (h₂₁.nextLocals N₂ N₁ h₂ h₁)
  cases Φ₁
  cases Φ₂
  simp_all

/-- The original transition form is subsumed by its componentwise union with
a branch, provided the branch's newly bound clocks satisfy the two
freshness conditions. This is the extension half of the transition-form extension argument. -/
theorem TransitionForm.subsumed_union_left (Φ Ψ : TransitionForm Clock Var)
    (houter : Disjoint
      ((Φ.union Ψ).current.resets.clocks \ Φ.current.resets.clocks)
      Φ.bodyFreeClocks)
    (hnext : ∀ N₁ N₃, Φ.nextPart = some N₁ →
      (Φ.union Ψ).nextPart = some N₃ →
      Disjoint (N₃.resets.clocks \ N₁.resets.clocks)
        (⋃ l ∈ N₁.locals, l.freeClocks \ N₁.resets.clocks)) :
    Φ ⊑ Φ.union Ψ := by
  refine
    { requiredResets := Set.empty_subset _
      currentConstraints := Set.subset_union_left
      currentResets := ClockResetSet.subset_union_left _ _
      currentLocals := Set.subset_union_left
      nextShape := ?_
      nextConstraints := ?_
      nextResets := ?_
      nextLocals := ?_
      outerFresh := houter
      nextFresh := hnext }
  · intro hs
    obtain ⟨N₁, h₁⟩ := Option.isSome_iff_exists.mp hs
    cases h₂ : Ψ.nextPart <;> simp [TransitionForm.union, unionNext, h₁, h₂]
  · intro N₁ N₃ h₁ h₃
    cases h₂ : Ψ.nextPart with
    | none =>
        rw [TransitionForm.nextPart_union, h₁, h₂] at h₃
        change some N₁ = some N₃ at h₃
        injection h₃ with hN
        subst N₃
        exact fun _ h => h
    | some N₂ =>
        rw [TransitionForm.nextPart_union, h₁, h₂] at h₃
        change some (N₁.union N₂) = some N₃ at h₃
        injection h₃ with hN
        subst N₃
        exact Set.subset_union_left
  · intro N₁ N₃ h₁ h₃
    cases h₂ : Ψ.nextPart with
    | none =>
        rw [TransitionForm.nextPart_union, h₁, h₂] at h₃
        change some N₁ = some N₃ at h₃
        injection h₃ with hN
        subst N₃
        exact ClockResetSet.subset_refl _
    | some N₂ =>
        rw [TransitionForm.nextPart_union, h₁, h₂] at h₃
        change some (N₁.union N₂) = some N₃ at h₃
        injection h₃ with hN
        subst N₃
        exact ClockResetSet.subset_union_left _ _
  · intro N₁ N₃ h₁ h₃
    cases h₂ : Ψ.nextPart with
    | none =>
        rw [TransitionForm.nextPart_union, h₁, h₂] at h₃
        change some N₁ = some N₃ at h₃
        injection h₃ with hN
        subst N₃
        exact fun _ h => h
    | some N₂ =>
        rw [TransitionForm.nextPart_union, h₁, h₂] at h₃
        change some (N₁.union N₂) = some N₃ at h₃
        injection h₃ with hN
        subst N₃
        exact Set.subset_union_left

/-- The branch transition form is also subsumed by the normalized union.
Unlike the left-extension direction, this uses consistency because reset
union is left-biased. This is the branch-coverage half of
the transition-form extension argument. -/
theorem TransitionForm.subsumed_union_right (Φ Ψ : TransitionForm Clock Var)
    (hcurrentCon : Φ.current.resets.Consistent Ψ.current.resets)
    (hnextCon : ∀ N₁ N₂, Φ.nextPart = some N₁ → Ψ.nextPart = some N₂ →
      N₁.resets.Consistent N₂.resets)
    (houter : Disjoint
      ((Φ.union Ψ).current.resets.clocks \ Ψ.current.resets.clocks)
      Ψ.bodyFreeClocks)
    (hnext : ∀ N₂ N₃, Ψ.nextPart = some N₂ →
      (Φ.union Ψ).nextPart = some N₃ →
      Disjoint (N₃.resets.clocks \ N₂.resets.clocks)
        (⋃ l ∈ N₂.locals, l.freeClocks \ N₂.resets.clocks)) :
    Ψ ⊑ Φ.union Ψ := by
  refine
    { requiredResets := Set.empty_subset _
      currentConstraints := Set.subset_union_right
      currentResets := ClockResetSet.subset_union_right _ _ hcurrentCon
      currentLocals := Set.subset_union_right
      nextShape := ?_
      nextConstraints := ?_
      nextResets := ?_
      nextLocals := ?_
      outerFresh := houter
      nextFresh := hnext }
  · intro hs
    obtain ⟨N₂, h₂⟩ := Option.isSome_iff_exists.mp hs
    cases h₁ : Φ.nextPart <;> simp [TransitionForm.union, unionNext, h₁, h₂]
  · intro N₂ N₃ h₂ h₃
    cases h₁ : Φ.nextPart with
    | none =>
        rw [TransitionForm.nextPart_union, h₁, h₂] at h₃
        change some N₂ = some N₃ at h₃
        injection h₃ with hN
        subst N₃
        exact fun _ h => h
    | some N₁ =>
        rw [TransitionForm.nextPart_union, h₁, h₂] at h₃
        change some (N₁.union N₂) = some N₃ at h₃
        injection h₃ with hN
        subst N₃
        exact Set.subset_union_right
  · intro N₂ N₃ h₂ h₃
    cases h₁ : Φ.nextPart with
    | none =>
        rw [TransitionForm.nextPart_union, h₁, h₂] at h₃
        change some N₂ = some N₃ at h₃
        injection h₃ with hN
        subst N₃
        exact ClockResetSet.subset_refl _
    | some N₁ =>
        rw [TransitionForm.nextPart_union, h₁, h₂] at h₃
        change some (N₁.union N₂) = some N₃ at h₃
        injection h₃ with hN
        subst N₃
        exact ClockResetSet.subset_union_right _ _ (hnextCon N₁ N₂ h₁ h₂)
  · intro N₂ N₃ h₂ h₃
    cases h₁ : Φ.nextPart with
    | none =>
        rw [TransitionForm.nextPart_union, h₁, h₂] at h₃
        change some N₂ = some N₃ at h₃
        injection h₃ with hN
        subst N₃
        exact fun _ h => h
    | some N₁ =>
        rw [TransitionForm.nextPart_union, h₁, h₂] at h₃
        change some (N₁.union N₂) = some N₃ at h₃
        injection h₃ with hN
        subst N₃
        exact Set.subset_union_right

/-- All side conditions for normalizing the conjunction of two transition
forms after alpha-converting their reset-bound clocks. -/
structure TransitionForm.UnionCompatible
    (Φ Ψ : TransitionForm Clock Var) : Prop where
  leftSubsumed : Φ ⊑ Φ.union Ψ
  rightSubsumed : Ψ ⊑ Φ.union Ψ
  currentConsistent : Φ.current.resets.Consistent Ψ.current.resets
  nextConsistent : ∀ N₁ N₂, Φ.nextPart = some N₁ → Ψ.nextPart = some N₂ →
    N₁.resets.Consistent N₂.resets

/-- The expansion information needed by closure construction.  `rule` is a
relation because clocked rules choose fresh clock names. `branchTransitionForm`
records the alpha-conversion and reset merging described at
`app:expansion-branch-clocks`; its final argument is the resulting transition
form to which syntactic subsumption applies. -/
structure ExpansionRules (Clock Var : Type*) where
  rule : IntervalPredicate Clock Var → ExpansionRule Clock Var → Prop
  branchTransitionForm : ClockResetSet Clock → Judgement Clock Var →
    TransitionForm Clock Var → Prop
  branchTransitionForm_mono : ∀ {Λ₁ Λ₂ Ψ B}, Λ₁.Subset Λ₂ →
    Disjoint (Λ₂.clocks \ Λ₁.clocks) (Ψ.freeClocks \ Λ₁.clocks) →
    branchTransitionForm Λ₁ Ψ B → branchTransitionForm Λ₂ Ψ B
  branchFreeClocks : ∀ {p R Ψ}, rule p R → Ψ ∈ R.branches →
    Ψ.freeClocks ⊆ p.clockSet
  branchTransitionForm_reduced : ∀ {p R Ψ Λ B q}, rule p R → Ψ ∈ R.branches →
    branchTransitionForm Λ Ψ B → Judgement.predicate q ∈ B.current.locals →
      q.complexity < p.complexity
  /-- Transition-form representation combines the enclosing reset set with the branch's resets
  without changing branch satisfaction. This includes the alpha-conversion
  convention from `app:expansion-branch-clocks`. -/
  branchTransitionForm_satisfies_iff : ∀ {Ψ Λ B}, branchTransitionForm Λ Ψ B →
    ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
      (α : ClockValuation Clock) (k : Judgement.Position P),
      B.Satisfies σ P α k ↔
        Judgement.Satisfies σ P (Λ.apply α) k Ψ
  branchTransitionForm_nonPredicateSatisfies_iff : ∀ {Ψ Λ B}, branchTransitionForm Λ Ψ B →
    ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
      (α : ClockValuation Clock) (k : Judgement.Position P),
      B.NonPredicateSatisfies σ P α k ↔
        Judgement.NonPredicateSatisfies σ P (Λ.apply α) k Ψ
  /-- Recursive invariant evaluation of the raw branch supplies the direct
  current-local invariant of its anchored transition form. -/
  branchTransitionForm_currentInvariant : ∀ {Ψ Λ B}, branchTransitionForm Λ Ψ B →
    ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
      (α : ClockValuation Clock) (k : Judgement.Position P)
      (hk : k.1 < P.size),
      Judgement.EvaluatedInvariant σ P (Λ.apply α) k Ψ →
      Judgement.SetInvariant (P.interval ⟨k.1, hk⟩)
        (B.current.resets.apply α) B.current.locals
  /-- The same transition-form representation contract for the optional next-local component. -/
  branchTransitionForm_nextInvariant : ∀ {Ψ Λ B}, branchTransitionForm Λ Ψ B →
    ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
      (α : ClockValuation Clock) (k : Judgement.Position P)
      (hnext : k.1 + 1 < P.size) (N : StateForm Clock Var),
      B.nextPart = some N →
      Judgement.EvaluatedInvariant σ P (Λ.apply α) k Ψ →
      Judgement.SetInvariant (P.interval ⟨k.1 + 1, hnext⟩)
        (N.resets.apply (ClockResetSet.elapse (B.current.resets.apply α)
          (Judgement.duration P ⟨k.1, by omega⟩))) N.locals

namespace ExpansionRules

variable {Clock Var : Type*}

/-- Whether the rule family assigns an expansion rule to `p`. -/
def HasRule (E : ExpansionRules Clock Var) (p : IntervalPredicate Clock Var) : Prop :=
  ∃ R, E.rule p R

/-- Definition 4.6.  The branch transition-form relation
encapsulates the equivalent revised presentation using a compatible
subset `Γ` of the enclosing reset set. -/
def RuleClosedFor (E : ExpansionRules Clock Var) (Φ : TransitionForm Clock Var)
    (p : IntervalPredicate Clock Var) : Prop :=
  Judgement.predicate p ∈ Φ.current.locals ∧
    (¬ E.HasRule p ∨
      ∃ R, E.rule p R ∧
        ∃ Ψ ∈ R.branches, ∃ B,
          E.branchTransitionForm Φ.current.resets Ψ B ∧ B ⊑ Φ)

/-- A transition form is closed when every interval predicate in its current
local component is rule-closed. -/
def IsClosed (E : ExpansionRules Clock Var) (Φ : TransitionForm Clock Var) : Prop :=
  ∀ p, Judgement.predicate p ∈ Φ.current.locals → E.RuleClosedFor Φ p

/-- Single-predicate expansion. A nontrivial expansion is a minimal
rule-closed extension for the selected current interval predicate. -/
def PExpansion (E : ExpansionRules Clock Var) (p : IntervalPredicate Clock Var)
    (Φ Φ' : TransitionForm Clock Var) : Prop :=
  Judgement.predicate p ∈ Φ.current.locals ∧
    ((E.RuleClosedFor Φ p ∧ Φ' = Φ) ∨
      (¬ E.RuleClosedFor Φ p ∧ (Φ ⊑ Φ') ∧ E.RuleClosedFor Φ' p ∧
        ∀ Θ : TransitionForm Clock Var,
          (Φ ⊑ Θ) → E.RuleClosedFor Θ p → (Θ ⊑ Φ') → (Φ' ⊑ Θ)))

end ExpansionRules

namespace TransitionForm

/-- Remove one current local judgement without changing constraints, resets,
or the optional next component. -/
def eraseCurrentLocal (J : Judgement Clock Var)
    (Φ : TransitionForm Clock Var) : TransitionForm Clock Var :=
  { current :=
      { constraints := Φ.current.constraints
        constraints_finite := Φ.current.constraints_finite
        resets := Φ.current.resets
        locals := Φ.current.locals \ {J}
        locals_finite := Φ.current.locals_finite.sdiff
        locals_are_local := fun K hK => Φ.current.locals_are_local K hK.1 }
    nextPart := Φ.nextPart }

theorem subsumed_eraseCurrentLocal
    (J : Judgement Clock Var) (Φ : TransitionForm Clock Var) :
    Φ.eraseCurrentLocal J ⊑ Φ := by
  refine ⟨by intro c hc; exact hc.elim, fun _ h => h,
    ClockResetSet.subset_refl _, fun _ h => h.1, fun h => h,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro N₁ N₂ h₁ h₂
    have h₁' : Φ.nextPart = some N₁ := by simpa [eraseCurrentLocal] using h₁
    rw [h₂] at h₁'
    cases h₁'
    exact fun _ h => h
  · intro N₁ N₂ h₁ h₂
    have h₁' : Φ.nextPart = some N₁ := by simpa [eraseCurrentLocal] using h₁
    rw [h₂] at h₁'
    cases h₁'
    exact ClockResetSet.subset_refl _
  · intro N₁ N₂ h₁ h₂
    have h₁' : Φ.nextPart = some N₁ := by simpa [eraseCurrentLocal] using h₁
    rw [h₂] at h₁'
    cases h₁'
    exact fun _ h => h
  · simp [eraseCurrentLocal]
  · intro N₁ N₂ h₁ h₂
    have h₁' : Φ.nextPart = some N₁ := by simpa [eraseCurrentLocal] using h₁
    rw [h₂] at h₁'
    cases h₁'
    simp

theorem source_subsumed_eraseCurrentLocal
    {J : Judgement Clock Var} {Φ Φ' : TransitionForm Clock Var}
    (hsub : Φ ⊑ Φ') (hJ : J ∉ Φ.current.locals) :
    Φ ⊑ Φ'.eraseCurrentLocal J := by
  refine ⟨hsub.requiredResets, hsub.currentConstraints, hsub.currentResets,
    ?_, hsub.nextShape, ?_, ?_, ?_, ?_, ?_⟩
  · intro K hK
    exact ⟨hsub.currentLocals hK, fun hEq => hJ (hEq ▸ hK)⟩
  · simpa [eraseCurrentLocal] using hsub.nextConstraints
  · simpa [eraseCurrentLocal] using hsub.nextResets
  · simpa [eraseCurrentLocal] using hsub.nextLocals
  · simpa [eraseCurrentLocal] using hsub.outerFresh
  · simpa [eraseCurrentLocal] using hsub.nextFresh

theorem not_subsumed_eraseCurrentLocal
    {J : Judgement Clock Var} {Φ : TransitionForm Clock Var}
    (hJ : J ∈ Φ.current.locals) : ¬ (Φ ⊑ Φ.eraseCurrentLocal J) := by
  intro hsub
  exact (hsub.currentLocals hJ).2 rfl

end TransitionForm

namespace ExpansionRules

theorem PExpansion.extension {E : ExpansionRules Clock Var}
    {p : IntervalPredicate Clock Var} {Φ Φ' : TransitionForm Clock Var}
    (h : E.PExpansion p Φ Φ') : Φ ⊑ Φ' := by
  rcases h.2 with ⟨_, rfl⟩ | h
  · exact syntacticallySubsumed_refl (∅ : Set Clock) _
      (by intro c hc; exact hc.elim)
  · exact h.2.1

theorem PExpansion.target_ruleClosed {E : ExpansionRules Clock Var}
    {p : IntervalPredicate Clock Var} {Φ Φ' : TransitionForm Clock Var}
    (h : E.PExpansion p Φ Φ') : E.RuleClosedFor Φ' p := by
  rcases h.2 with ⟨hc, rfl⟩ | h
  · exact hc
  · exact h.2.2.1

/-- Every current interval predicate
introduced by a nontrivial `p`-expansion has lower complexity than `p`. -/
theorem PExpansion.localExpansionShape
    {E : ExpansionRules Clock Var} {p q : IntervalPredicate Clock Var}
    {Φ Φ' : TransitionForm Clock Var}
    (hopen : ¬ E.RuleClosedFor Φ p) (hexp : E.PExpansion p Φ Φ')
    (hq' : Judgement.predicate q ∈ Φ'.current.locals)
    (hq : Judgement.predicate q ∉ Φ.current.locals) :
    q.complexity < p.complexity := by
  rcases hexp with ⟨hp, hid | hnontrivial⟩
  · exact (hopen hid.1).elim
  · rcases hnontrivial with ⟨_, hsub, hclosed, hminimal⟩
    rcases hclosed with ⟨hp', hnorule | ⟨R, hR, Ψ, hΨ, B, hB, hBsub⟩⟩
    · exact (hopen ⟨hp, Or.inl hnorule⟩).elim
    · apply E.branchTransitionForm_reduced hR hΨ hB
      by_contra hqB
      let Θ := Φ'.eraseCurrentLocal (Judgement.predicate q)
      have hΦΘ : Φ ⊑ Θ :=
        TransitionForm.source_subsumed_eraseCurrentLocal hsub hq
      have hBΘ : B ⊑ Θ :=
        TransitionForm.source_subsumed_eraseCurrentLocal hBsub hqB
      have hp_ne_q : Judgement.predicate p ≠ Judgement.predicate q := by
        intro hpq
        exact hq (hpq ▸ hp)
      have hclosedΘ : E.RuleClosedFor Θ p := by
        refine ⟨⟨hp', ?_⟩, Or.inr ⟨R, hR, Ψ, hΨ, B, hB, hBΘ⟩⟩
        exact fun hpq => hp_ne_q hpq
      have hΘΦ' : Θ ⊑ Φ' :=
        TransitionForm.subsumed_eraseCurrentLocal _ _
      have hΦ'Θ : Φ' ⊑ Θ := hminimal Θ hΦΘ hclosedΘ hΘΦ'
      exact TransitionForm.not_subsumed_eraseCurrentLocal hq' hΦ'Θ

/-- The structural core of the local expansion shape argument: every newly added
current predicate occurs in any branch transition form witnessing target
rule-closure for the expanded predicate. -/
theorem PExpansion.newPredicate_mem_witnessBranch
    {E : ExpansionRules Clock Var} {p q : IntervalPredicate Clock Var}
    {Φ Φ' : TransitionForm Clock Var}
    (hopen : ¬ E.RuleClosedFor Φ p) (hexp : E.PExpansion p Φ Φ')
    (hq' : Judgement.predicate q ∈ Φ'.current.locals)
    (hq : Judgement.predicate q ∉ Φ.current.locals)
    {R : ExpansionRule Clock Var} {Ψ : Judgement Clock Var}
    {B : TransitionForm Clock Var}
    (hR : E.rule p R) (hΨ : Ψ ∈ R.branches)
    (hB : E.branchTransitionForm Φ'.current.resets Ψ B) (hBsub : B ⊑ Φ') :
    Judgement.predicate q ∈ B.current.locals := by
  by_contra hqB
  rcases hexp.2 with hid | hnontrivial
  · exact hopen hid.1
  · rcases hnontrivial with ⟨_, hsub, _, hminimal⟩
    let Θ := Φ'.eraseCurrentLocal (Judgement.predicate q)
    have hΦΘ : Φ ⊑ Θ :=
      TransitionForm.source_subsumed_eraseCurrentLocal hsub hq
    have hBΘ : B ⊑ Θ :=
      TransitionForm.source_subsumed_eraseCurrentLocal hBsub hqB
    have hp_ne_q : Judgement.predicate p ≠ Judgement.predicate q := by
      intro hpq
      exact hq (hpq ▸ hexp.1)
    have hclosedΘ : E.RuleClosedFor Θ p := by
      refine ⟨⟨hexp.target_ruleClosed.1, ?_⟩,
        Or.inr ⟨R, hR, Ψ, hΨ, B, hB, hBΘ⟩⟩
      exact fun hpq => hp_ne_q hpq
    have hΘΦ' : Θ ⊑ Φ' := TransitionForm.subsumed_eraseCurrentLocal _ _
    have hΦ'Θ : Φ' ⊑ Θ := hminimal Θ hΦΘ hclosedΘ hΘΦ'
    exact TransitionForm.not_subsumed_eraseCurrentLocal hq' hΦ'Θ

/-- A predicate property holds for all direct current predicates. This
abstracts the valuation-dependent invariant while isolating the structural
expansion argument. -/
def AllCurrentPredicates
    (Φ : TransitionForm Clock Var) (Property : IntervalPredicate Clock Var → Prop) : Prop :=
  ∀ p, Judgement.predicate p ∈ Φ.current.locals → Property p

/-- Invariant obligation of the optional next component at a nonterminal
partition position. -/
def _root_.STLTableau.TransitionForm.NextInvariantAt {σ : FiniteSignal Var}
    (Φ : TransitionForm Clock Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P)
    (hnext : k.1 + 1 < P.size) : Prop :=
  ∀ N, Φ.nextPart = some N →
    Judgement.SetInvariant (P.interval ⟨k.1 + 1, hnext⟩)
      (N.resets.apply (ClockResetSet.elapse (Φ.current.resets.apply α)
        (Judgement.duration P ⟨k.1, by omega⟩))) N.locals

/-- The current and optional-next invariant asserted by
Proposition 4.16 at a nonterminal position. -/
def _root_.STLTableau.TransitionForm.InvariantAt {σ : FiniteSignal Var}
    (Φ : TransitionForm Clock Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P)
    (hk : k.1 < P.size) : Prop :=
  Judgement.SetInvariant (P.interval ⟨k.1, by omega⟩)
      (Φ.current.resets.apply α) Φ.current.locals ∧
    ∀ hnext : k.1 + 1 < P.size, Φ.NextInvariantAt P α k hnext

/-- Monotonicity of rule closure. -/
theorem RuleClosedFor.mono {E : ExpansionRules Clock Var}
    {Φ Φ' : TransitionForm Clock Var} {p : IntervalPredicate Clock Var}
    (hclosed : E.RuleClosedFor Φ p) (hsub : Φ ⊑ Φ') :
    E.RuleClosedFor Φ' p := by
  refine ⟨hsub.currentLocals hclosed.1, ?_⟩
  rcases hclosed.2 with hn | hbranch
  · exact Or.inl hn
  · right
    obtain ⟨R, hR, Ψ, hΨ, B, hB, hBΦ⟩ := hbranch
    exact ⟨R, hR, Ψ, hΨ, B,
      E.branchTransitionForm_mono hsub.currentResets (by
        apply Set.disjoint_left.2
        intro c hextra hfree
        apply Set.disjoint_left.1 hsub.outerFresh hextra
        refine ⟨Or.inl (Set.mem_iUnion₂.2 ⟨Judgement.predicate p, hclosed.1, ?_⟩), hfree.2⟩
        exact E.branchFreeClocks hR hΨ hfree.1) hB,
      hBΦ.trans hsub⟩

/-- Definition 4.8: a minimal closed extension of `Φ`.  Minimality
is stated order-theoretically, without choosing an equality test for syntax. -/
structure IsClosure (E : ExpansionRules Clock Var)
    (Φ Φc : TransitionForm Clock Var) : Prop where
  extension : Φ ⊑ Φc
  closed : E.IsClosed Φc
  minimal : ∀ (Θ : TransitionForm Clock Var),
    (Φ ⊑ Θ) → E.IsClosed Θ → (Θ ⊑ Φc) → (Φc ⊑ Θ)

end ExpansionRules

end STLTableau
