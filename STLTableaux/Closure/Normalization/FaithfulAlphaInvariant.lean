import STLTableaux.Closure.Normalization.FaithfulAlphaNormalization
import STLTableaux.Semantics.Invariants.EvaluatedInvariant

namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace Local
@[simp] theorem evaluatedInvariant_rename (l : Local Clock Var) (e : Equiv.Perm Clock)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    (l.rename e).EvaluatedInvariant σ P α k ↔ l.EvaluatedInvariant σ P (α ∘ e) k := by
  cases l with
  | terminal => rfl
  | marker => rfl
  | predicate p => exact forall_congr' (fun hk => p.invariant_rename e σ P α k hk)

theorem evaluatedInvariant_congr (l : Local Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α β : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (h : ∀ c ∈ l.freeClocks, α c = β c) :
    l.EvaluatedInvariant σ P α k ↔ l.EvaluatedInvariant σ P β k :=
  Judgement.evaluatedInvariant_congr_of_agree σ P l.toJudgement α β k h
end Local
namespace StateForm
@[simp] theorem evaluatedInvariant_rename (S : StateForm Clock Var) (e : Equiv.Perm Clock)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    (S.rename e).EvaluatedInvariant σ P α k ↔ S.EvaluatedInvariant σ P (α ∘ e) k := by
  simp only [rename, EvaluatedInvariant, Set.forall_mem_image,
    Local.evaluatedInvariant_rename, ClockResetSet.apply_rename]

theorem evaluatedInvariant_congr (S : StateForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α β : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (h : ∀ c ∈ S.freeClocks, α c = β c) :
    S.EvaluatedInvariant σ P α k ↔ S.EvaluatedInvariant σ P β k := by
  apply forall_congr'; intro l
  apply forall_congr'; intro hl
  apply Local.evaluatedInvariant_congr
  intro c hc
  cases he : S.resets.value c with
  | some a => simp [ClockResetSet.apply, he]
  | none =>
      have hn : c ∉ S.resets.clocks := by
        rintro ⟨a,ha⟩; rw [he] at ha; cases ha
      simpa only [ClockResetSet.apply,he] using h c (Or.inr ⟨⟨l,hl,hc⟩,hn⟩)

end StateForm
end STLTableau.Section3
