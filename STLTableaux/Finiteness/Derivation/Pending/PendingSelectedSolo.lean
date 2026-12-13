import STLTableaux.Finiteness.Derivation.Pending.PendingSelectedStep

/-! Singleton positive-step integration from the actual owned input. Semantic
source premises and the strict canonical measure are derived, not assumed. -/
namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

/-- Literal residual absence forces a singleton current spine and no future
payloads. Guards and the inherited reset contribute no pending weight. -/
theorem owned_selected_solo_weight
    {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    (owned : OwnedPending J R W) (p : Predicate Clock Var)
    (left right : List (Local Clock Var))
    (hsplit : owned.locals = left ++ .predicate p :: right)
    (hAbsent : foldCurrent ((left ++ right).map Local.toJudgement ++
      owned.nextInputs.map Section3.Judgement.next) = none) :
    pendingWeight owned.canonical = pendingWeight (.predicate p) := by
  have hempty : left ++ right = [] ∧ owned.nextInputs = [] := by
    simpa only [foldCurrent_none_iff,List.append_eq_nil_iff,List.map_eq_nil_iff] using hAbsent
  obtain ⟨hleft,hright⟩ := List.append_eq_nil_iff.mp hempty.1
  have hlocals : owned.locals = [.predicate p] := by
    rw [hsplit,hleft,hright]
    rfl
  have hBody : foldCurrent (owned.locals.map Local.toJudgement ++
      owned.nextInputs.map Section3.Judgement.next) = some (.predicate p) := by
    simp [hlocals,hempty.2,foldCurrent,optionalConj,Local.toJudgement]
  exact canonical_body_weight owned.shape hBody

end STLTableau.Section4.Finiteness
