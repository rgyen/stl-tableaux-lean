import STLTableaux.Semantics.Invariants.NumericInvariant

namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace Local
@[simp] theorem evaluatedNumeric_rename (l : Local Clock Var) (e : Equiv.Perm Clock)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    (l.rename e).Numeric σ P α k ↔ l.Numeric σ P (α ∘ e) k := by
  cases l with
  | terminal => rfl
  | marker => rfl
  | predicate p => exact forall_congr' (fun hk => p.numeric_rename e (P.interval ⟨k.1,hk⟩) α)

theorem evaluatedNumeric_congr (l : Local Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α β : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (h : ∀ c ∈ l.freeClocks, α c = β c) :
    l.Numeric σ P α k ↔ l.Numeric σ P β k :=
  Judgement.numeric_congr l.toJudgement σ P α β k h
end Local
namespace StateForm
@[simp] theorem evaluatedNumeric_rename (S : StateForm Clock Var) (e : Equiv.Perm Clock)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    (S.rename e).EvaluatedNumeric σ P α k ↔ S.EvaluatedNumeric σ P (α ∘ e) k := by
  simp only [rename, EvaluatedNumeric, Set.forall_mem_image,
    Local.evaluatedNumeric_rename, ClockResetSet.apply_rename]

theorem evaluatedNumeric_congr (S : StateForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α β : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (h : ∀ c ∈ S.freeClocks, α c = β c) :
    S.EvaluatedNumeric σ P α k ↔ S.EvaluatedNumeric σ P β k := by
  apply forall_congr'; intro l
  apply forall_congr'; intro hl
  apply Local.evaluatedNumeric_congr
  intro c hc
  cases he : S.resets.value c with
  | some a => simp [ClockResetSet.apply, he]
  | none =>
      have hn : c ∉ S.resets.clocks := by
        rintro ⟨a,ha⟩; rw [he] at ha; cases ha
      simpa only [ClockResetSet.apply,he] using h c (Or.inr ⟨⟨l,hl,hc⟩,hn⟩)

end StateForm
end STLTableau.Section3
