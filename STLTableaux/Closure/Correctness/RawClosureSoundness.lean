/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Correctness.FaithfulClosureSoundness
import STLTableaux.Closure.Expansion.BranchwisePotential
import STLTableaux.Closure.Support.RawClosureReadiness

/-! Raw C.16 and closure soundness along literal expansion paths. Only the
numeric invariant clauses used by local rule soundness are propagated. -/
namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace ConcreteMixed

private theorem state_guardTypes_holds (S : StateForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hs : S.nonPredicateHolds σ P α k) :
    (S.restrictLocals Local.IsMarker).holds σ P α k := by
  refine ⟨hs.1, ?_⟩
  intro l hl
  cases l with
  | terminal => exact hl.2.elim
  | predicate p => exact hl.2.elim
  | marker m => exact hs.2 (.marker m) hl.1

private theorem guardTypes_holds (F : TransitionForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hs : F.nonPredicateHolds σ P α k) :
    (F.restrictLocals Local.IsMarker Local.IsMarker).holds σ P α k := by
  refine ⟨state_guardTypes_holds F.current σ P α k hs.1, ?_⟩
  cases hn : F.nextPart with
  | none => simp [TransitionForm.restrictLocals, hn]
  | some N =>
      have hnext := hs.2
      simp only [hn] at hnext
      simp only [TransitionForm.restrictLocals, hn, Option.map_some]
      by_cases hk : k.1 < P.size
      · simp only [dif_pos hk] at hnext ⊢
        exact state_guardTypes_holds N σ P _ _ hnext
      · simp only [dif_neg hk] at hnext

private theorem branchwise_step_numeric [DecidableEq Clock]
    {p : Predicate Clock Var} {F G : TransitionForm Clock Var}
    (hp : Local.predicate p ∈ F.current.locals) (h : catalogue.BranchwisePExpansion p F G)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hi : F.EvaluatedNumeric σ P α k)
    (hs : (G.restrictLocals Local.IsMarker Local.IsMarker).holds σ P α k) :
    G.EvaluatedNumeric σ P α k := by
  rcases h.eq_union_or_identity with ⟨_, rfl⟩ | ⟨B, hb, hu, rfl⟩
  · exact hi
  · have hTypeB := hu.right.type_subsumption.2.sound σ P α k hs
    have hB := NumericBranch.mixed_preserves_of_guardTypes hb σ P α k
      (hi.1 (.predicate p) hp)
      ((B.restrictLocals Local.IsMarker Local.IsMarker).nonPredicate_of_holds σ P α k hTypeB)
    exact evaluatedNumeric_union hu σ P α k hi hB

private theorem branchwise_path_subsumed [DecidableEq Clock]
    {F G : TransitionForm Clock Var}
    (h : ExpansionFamily.CurrentExpansionPath catalogue.BranchwisePExpansion F G) :
    SyntacticallySubsumed F G := by
  induction h with
  | nil => exact .refl _
  | cons _ hs _ ih => exact hs.extension.trans ih

private theorem branchwise_path_numeric [DecidableEq Clock]
    {F G : TransitionForm Clock Var}
    (h : ExpansionFamily.CurrentExpansionPath catalogue.BranchwisePExpansion F G)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hi : F.EvaluatedNumeric σ P α k)
    (hs : (G.restrictLocals Local.IsMarker Local.IsMarker).holds σ P α k) :
    G.EvaluatedNumeric σ P α k := by
  induction h with
  | nil => exact hi
  | cons hp hstep htail ih =>
      have hs' := (branchwise_path_subsumed htail).type_subsumption.2.sound σ P α k hs
      exact ih (branchwise_step_numeric hp hstep σ P α k hi hs') hs

/-- The closure-invariant corollary: project to guards, resets and
type judgements at both positions. The final closure supplies this data
for each step, and the numeric conjuncts propagate along the literal path. -/
theorem minimal_closure_numeric_of_guardTypes [DecidableEq Clock]
    {anchor F : TransitionForm Clock Var} (hc : catalogue.IsClosure anchor F)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hi : anchor.EvaluatedNumeric σ P α k)
    (hs : (F.restrictLocals Local.IsMarker Local.IsMarker).holds σ P α k) :
    F.EvaluatedNumeric σ P α k :=
  by
  have level := all_closures_mem_literal_level_at_potential anchor F hc
  have path : ExpansionFamily.CurrentExpansionPath catalogue.BranchwisePExpansion anchor F := by
    have build : ∀ i {G}, G ∈ literalExpansionLevel anchor i →
        ExpansionFamily.CurrentExpansionPath catalogue.BranchwisePExpansion anchor G := by
      intro i
      induction i with
      | zero => intro G hG; have he : G = anchor := hG; subst G; exact .nil anchor
      | succ i ih =>
        intro G hG
        obtain ⟨H, hH, p, hp, hs⟩ := hG
        exact (ih hH).append (.cons hp hs (.nil G))
    exact build _ level
  exact branchwise_path_numeric path σ P α k hi hs

/-- The non-predicate conditions of a trace imply the guard and marker
conditions used to propagate the numeric invariant. -/
theorem minimal_closure_numeric [DecidableEq Clock]
    {anchor F : TransitionForm Clock Var} (hc : catalogue.IsClosure anchor F)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hi : anchor.EvaluatedNumeric σ P α k)
    (hs : F.nonPredicateHolds σ P α k) : F.EvaluatedNumeric σ P α k :=
  minimal_closure_numeric_of_guardTypes hc σ P α k hi (guardTypes_holds F σ P α k hs)

/-- Theorem 4.14 (closure soundness). If the atomic projection is satisfied,
the closure is satisfied. The numeric invariant is transported along an
expansion path. -/
theorem minimal_closure_holds_of_atomicProjection [DecidableEq Clock]
    {anchor F : TransitionForm Clock Var} (hc : catalogue.IsClosure anchor F)
    (hadmit : ∀ p, Local.predicate p ∈ F.current.locals → catalogue.Admitted p)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hi : anchor.EvaluatedNumeric σ P α k)
    (hs : F.atomicProjection.holds σ P α k) : F.holds σ P α k := by
  have hnum := minimal_closure_numeric hc σ P α k hi
    (F.nonPredicate_of_atomicProjection σ P α k hs)
  exact catalogue.closed_holds_of_atomicProjection_numeric
    (fun hb => NumericBranch.mixed_sound hb) hc.closed hadmit σ P α k hnum hs


end ConcreteMixed
end STLTableau.Section3
