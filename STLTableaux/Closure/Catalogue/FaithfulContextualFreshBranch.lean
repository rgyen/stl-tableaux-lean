import STLTableaux.Closure.Catalogue.FaithfulFreshBranch

namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace TransitionForm

theorem underReset_holds (F : TransitionForm Clock Var) (Λ : ClockResetSet Clock)
    (hg : F.current.guards = ∅) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    (F.underReset Λ).holds σ P α k ↔ F.holds σ P (Λ.apply α) k := by
  simp only [underReset,holds,StateForm.holds,hg,Set.mem_empty_iff_false,
    IsEmpty.forall_iff,implies_true, true_and,ClockResetSet.apply_union_eq_comp]

theorem underReset_evaluatedInvariant (F : TransitionForm Clock Var) (Λ : ClockResetSet Clock)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    (F.underReset Λ).EvaluatedInvariant σ P α k ↔
      F.EvaluatedInvariant σ P (Λ.apply α) k := by
  simp only [underReset,EvaluatedInvariant,StateForm.EvaluatedInvariant,
    ClockResetSet.apply_union_eq_comp]

theorem AlphaEquivalent.current_guards {F G : TransitionForm Clock Var}
    (h : AlphaEquivalent F G) : F.current.guards = G.current.guards := by
  induction h with
  | refl => rfl
  | outer => rfl
  | next => rfl
  | symm h ih => exact ih.symm
  | trans h g ih ig => exact ih.trans ig

/-- Reset compatibility and the two literal no-capture tests suffice for
normal union. This form allows identical inherited enclosing assignments. -/
theorem unionCompatible_of_captureFree (Φ Ψ : TransitionForm Clock Var)
    (hcur : Φ.current.resets.Consistent Ψ.current.resets)
    (houterL : Disjoint Ψ.current.resets.clocks
      (Φ.bodyFreeClocks \ Φ.current.resets.clocks))
    (houterR : Disjoint Φ.current.resets.clocks
      (Ψ.bodyFreeClocks \ Ψ.current.resets.clocks))
    (hnL : ∀ N M, Φ.nextPart = some N → Ψ.nextPart = some M →
      Disjoint M.resets.clocks (N.localClocks \ N.resets.clocks))
    (hnR : ∀ N M, Φ.nextPart = some N → Ψ.nextPart = some M →
      Disjoint N.resets.clocks (M.localClocks \ M.resets.clocks))
    (hnCon : ∀ N M, Φ.nextPart = some N → Ψ.nextPart = some M →
      N.resets.Consistent M.resets) : Φ.UnionCompatible Ψ := by
  have hL : ComponentsIncluded Φ.current (Φ.union Ψ).current :=
    ⟨Set.subset_union_left,ClockResetSet.subset_union_left _ _,Set.subset_union_left⟩
  have hR : ComponentsIncluded Ψ.current (Φ.union Ψ).current :=
    ⟨Set.subset_union_right,ClockResetSet.subset_union_right _ _ hcur,Set.subset_union_right⟩
  refine ⟨⟨hL,?_,?_⟩,⟨hR,?_,?_⟩⟩
  · rw [show (Φ.union Ψ).current.resets.clocks =
        Φ.current.resets.clocks ∪ Ψ.current.resets.clocks from ClockResetSet.clocks_union _ _]
    exact (Set.disjoint_left.2 (fun _ hc hf => hf.2 hc)).union_left houterL
  · intro N hn
    cases hm : Ψ.nextPart with
    | none => exact ⟨N,by simp [union,unionNext,hn,hm],
        ⟨fun _ h => h,fun _ _ h => h,fun _ h => h⟩,
        Set.disjoint_left.2 (fun _ h f => f.2 h)⟩
    | some M =>
        refine ⟨N.union M,by simp [union,unionNext,hn,hm],
          ⟨Set.subset_union_left,ClockResetSet.subset_union_left _ _,Set.subset_union_left⟩,?_⟩
        change Disjoint (N.resets.union M.resets).clocks _
        rw [ClockResetSet.clocks_union]
        exact (Set.disjoint_left.2 (fun _ hc hf => hf.2 hc)).union_left (hnL N M hn hm)
  · rw [show (Φ.union Ψ).current.resets.clocks =
        Φ.current.resets.clocks ∪ Ψ.current.resets.clocks from ClockResetSet.clocks_union _ _]
    exact houterR.union_left (Set.disjoint_left.2 (fun _ hc hf => hf.2 hc))
  · intro M hm
    cases hn : Φ.nextPart with
    | none => exact ⟨M,by simp [union,unionNext,hn,hm],
        ⟨fun _ h => h,fun _ _ h => h,fun _ h => h⟩,
        Set.disjoint_left.2 (fun _ h f => f.2 h)⟩
    | some N =>
        refine ⟨N.union M,by simp [union,unionNext,hn,hm],
          ⟨Set.subset_union_right,ClockResetSet.subset_union_right _ _ (hnCon N M hn hm),
            Set.subset_union_right⟩,?_⟩
        change Disjoint (N.resets.union M.resets).clocks _
        rw [ClockResetSet.clocks_union]
        exact (hnR N M hn hm).union_left (Set.disjoint_left.2 (fun _ hc hf => hf.2 hc))

end TransitionForm
end STLTableau.Section3
