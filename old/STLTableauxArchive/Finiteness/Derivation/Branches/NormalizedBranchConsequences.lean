/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Finiteness.Derivation.Branches.BranchTripleAnnotations
import STLTableaux.Finiteness.Derivation.Branches.RawBranchUpperShape
import STLTableauxArchive.Finiteness.Derivation.Branches.RawBranchTripleSupport

/-! Projection lemmas for normalized branch origins, reset support and triple indices. -/

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

/-- Exact actual-source classification in the normalized next state. The upper
alternative contains the literal raw freezing payload and marker witness. -/
theorem RawBranch.normalized_next_bounded_origin [DecidableEq Clock]
    {p : Predicate Clock Var} {B : MixedJ Clock Var} (hRaw : RawBranch p B)
    {F : Section3.TransitionForm Clock Var} (hSafe : SafeNormalization B F)
    {N : Section3.StateForm Clock Var} (hNext : F.nextPart = some N)
    (c d : Clock) (m q : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (hq : Local.predicate (.bounded c d m q kind I φ) ∈ N.locals) :
    (∃ b, p = .upper c b kind I φ ∧ c ≠ d ∧
      ∃ K ℓ, Conjunct B (.next K) ∧ q = Marker.complement ℓ ∧
        FrozenOccurrence K c d m ℓ kind I φ) ∨
      (∃ b, p = .bounded c d b q kind I φ ∧ c ≠ d) := by
  obtain ⟨K,hK,hqK⟩ := hRaw.normalized_next_predicate_origin hSafe hNext _ hq
  rcases hRaw.next_bounded_origin hK c d m q kind I φ hqK with
    ⟨b,hp,hcd,ℓ,hqℓ,hf⟩ | hb
  · exact Or.inl ⟨b,hp,hcd,K,ℓ,hK,hqℓ,hf⟩
  · exact Or.inr hb

/-- Normalization cannot multiply an actual branch's unique bounded next
continuation. This counts neither plain next demands nor retained annotations. -/
theorem RawBranch.normalized_next_bounded_unique [DecidableEq Clock]
    {p : Predicate Clock Var} {B : MixedJ Clock Var} (hRaw : RawBranch p B)
    {F : Section3.TransitionForm Clock Var} (hSafe : SafeNormalization B F)
    {N : Section3.StateForm Clock Var} (hNext : F.nextPart = some N)
    (c₁ d₁ : Clock) (m₁ q₁ : Marker) (kind₁ : TemporalKind) (I₁ : TimeInterval) (φ₁ : Formula Var)
    (c₂ d₂ : Clock) (m₂ q₂ : Marker) (kind₂ : TemporalKind) (I₂ : TimeInterval) (φ₂ : Formula Var)
    (hq₁ : Local.predicate (.bounded c₁ d₁ m₁ q₁ kind₁ I₁ φ₁) ∈ N.locals)
    (hq₂ : Local.predicate (.bounded c₂ d₂ m₂ q₂ kind₂ I₂ φ₂) ∈ N.locals) :
    Predicate.bounded c₁ d₁ m₁ q₁ kind₁ I₁ φ₁ =
      Predicate.bounded c₂ d₂ m₂ q₂ kind₂ I₂ φ₂ := by
  obtain ⟨K₁,hK₁,hqK₁⟩ := hRaw.normalized_next_predicate_origin hSafe hNext _ hq₁
  obtain ⟨K₂,hK₂,hqK₂⟩ := hRaw.normalized_next_predicate_origin hSafe hNext _ hq₂
  exact hRaw.next_bounded_unique hK₁ hK₂ c₁ d₁ m₁ q₁ kind₁ I₁ φ₁
    c₂ d₂ m₂ q₂ kind₂ I₂ φ₂ hqK₁ hqK₂

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

/-- A safely normalized next state of an actual branch never contains upper
locals. Such upper requirements exist only during current local resolution. -/
theorem RawBranch.normalized_next_no_upper [DecidableEq Clock]
    {p : Predicate Clock Var} {B : MixedJ Clock Var} (h : RawBranch p B)
    {F : Section3.TransitionForm Clock Var} (hSafe : SafeNormalization B F)
    {N : Section3.StateForm Clock Var} (hNext : F.nextPart = some N)
    (c : Clock) (m : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) :
    Local.predicate (.upper c m kind I φ) ∉ N.locals := by
  intro hq
  obtain ⟨K,hK,hqK⟩ := h.normalized_next_predicate_origin hSafe hNext _ hq
  exact h.literal_next_no_upper hK c m kind I φ hqK

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock]

/-- A selected branch uses only the source clocks and the selected fresh
clock. Its current children avoid the given history. -/
theorem exists_selected_branch_history_with_support [Infinite Clock]
    (p : Predicate Clock Var) (hp : p.Ready) (hn : ¬ p.IsAtomic) (Γ : MixedJ Clock Var)
    (W : Set Clock) (hW : W.Finite)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hi : ∀ hk : k.val < P.size, p.Invariant σ P α k hk)
    (hst : σ.StablePartition p.formula P)
    (hs : Judgement.holds σ P α k (.predicate p)) :
    ∃ (x : Clock) (B : MixedJ Clock Var) (F : Section3.TransitionForm Clock Var),
      x ∉ W ∪ syntaxClocks Γ ∪ syntaxClocks (.predicate p) ∧
      RawBranch p B ∧ FreshFor p B Γ ∧
      resetNames B ⊆ syntaxClocks (.predicate p) ∪ {x} ∧
      syntaxClocks B ⊆ syntaxClocks (.predicate p) ∪ {x} ∧
      Disjoint (syntaxClocks B \ syntaxClocks (.predicate p)) W ∧
      (∀ q ∈ B.currentPredicates, Disjoint (syntaxClocks (.predicate q)) W) ∧
      (∀ q ∈ B.currentPredicates, syntaxClocks (.predicate q) ⊆ {x}) ∧
      SafeNormalization B F ∧ F.current.guards = ∅ ∧
      F.holds σ P α k ∧ F.EvaluatedInvariant σ P α k ∧ F.UnderlyingStable σ P := by
  obtain ⟨x,B,F,hx,hB,hfresh,hreset,hhistory,hsafe,hguards,htrue,hfull,hstable⟩ :=
    exists_selected_branch_history p hp hn Γ W hW σ P α k hi hst hs
  exact ⟨x,B,F,hx,hB,hfresh,hreset,hB.syntaxClocks_subset_source_union_singleton x hreset,
    hB.new_support_disjoint_history W hhistory,
    hB.current_child_disjoint_history W hhistory,hB.current_child_subset_singleton x hreset,
    hsafe,hguards,htrue,hfull,hstable⟩

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3 Finiteness
variable {Clock Var : Type*}
variable [DecidableEq Clock]

/-- The support bound is supplied by the actual selected choice, rather than
 left as an extra assumption on a constructed path. -/
theorem OrdinaryChoice.guard_triple_indices
    {E : Set (Predicate Clock Var)} {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    {owned : OwnedPending J R W} (choice : OrdinaryChoice E owned)
    (t : FiniteInventory.Triple Clock Var) (hs : BranchTriple.SourceFits t choice.p)
    (hx : BranchTriple.FreshRoleFits t choice.p choice.x)
    {c : Clock} {a : NNReal} (ha : RawGuardAt c a choice.B) :
    ∃i j : Fin 3,c=FiniteInventory.clockAt t i ∧ a=FiniteInventory.endpoint t.interval j :=
  choice.branch.guard_triple_indices t hs choice.x hx choice.reset_support ha

theorem OrdinaryChoice.reset_triple_indices
    {E : Set (Predicate Clock Var)} {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    {owned : OwnedPending J R W} (choice : OrdinaryChoice E owned)
    (t : FiniteInventory.Triple Clock Var) (hs : BranchTriple.SourceFits t choice.p)
    (hx : BranchTriple.FreshRoleFits t choice.p choice.x)
    {c : Clock} {a : NNReal} (ha : RawResetAt c a choice.B) :
    ∃i j : Fin 3,c=FiniteInventory.clockAt t i ∧ a=FiniteInventory.endpoint t.interval j :=
  choice.branch.reset_triple_indices t hs choice.x hx choice.reset_support ha

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock]

/-- The actual canonical current reset avoids the source predicate and comes
from resets actually present in the chosen raw branch. This extra provenance
cannot be inferred from arbitrary structural equivalence alone. -/
theorem RawBranch.canonical_with_reset_support {p : Predicate Clock Var} {B : MixedJ Clock Var}
    (h : RawBranch p B) :
    ∃ (R : ClockResetSet Clock) (locals : List (Local Clock Var))
      (nextInputs : List (MixedJ Clock Var)) (C : MixedJ Clock Var),
      canonicalSyntax R [] locals nextInputs = some C ∧ StructuralEq B C ∧
      pendingWeight C ≤ pendingWeight B ∧ nextInputs.length ≤ 1 ∧
      (∀ K ∈ nextInputs, noNext K) ∧
      (R = ClockResetSet.empty ∨ ∃ c, R = ClockResetSet.singleton c 0) ∧
      (∃ F, SafeNormalization C F) ∧
      Disjoint R.clocks (syntaxClocks (.predicate p)) ∧ R.clocks ⊆ resetNames B := by
  obtain ⟨R, L, N, C, shape, regroup, weight, length, flat, reset, safe, disjoint, subset, _⟩ :=
    h.canonical_with_exact_reset_map
  exact ⟨R, L, N, C, shape, regroup, weight, length, flat, reset, safe, disjoint, subset⟩

end STLTableau.Section4.Finiteness
