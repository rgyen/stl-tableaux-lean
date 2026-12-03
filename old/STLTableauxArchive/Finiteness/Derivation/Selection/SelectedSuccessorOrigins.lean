import STLTableaux.Finiteness.Derivation.Selection.SelectedSuccessorOrigins
import STLTableauxArchive.Finiteness.Derivation.DerivationRelation

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
open TruthPartitionIntervals
namespace InputOrigins
variable {Clock Var : Type*} [DecidableEq Clock]
variable {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    {N : Section3.StateForm Clock Var}
    {J : MixedJ Clock Var} {W : Set Clock} {owned : OwnedPending J N.resets W}
    {O : InputOrigins σ P α k N} {H Er : MixedJ Clock Var}
    {T : SelectedTree O.eligible O.strictClocks owned H Er}
    {M : Section3.StateForm Clock Var}

theorem nonempty_origin_step [Infinite Clock] (O : InputOrigins σ P α k N)
    (hne : N.locals.Nonempty) :
    ∃ (J : MixedJ Clock Var) (W : Set Clock) (owned : OwnedPending J N.resets W)
      (H Er : MixedJ Clock Var) (F : Section3.TransitionForm Clock Var)
      (_T : SelectedTree O.eligible O.strictClocks owned H Er),
      owned.nextInputs = [] ∧ SafeNormalization J (.ofState N) ∧ NextPrivate J ∧
      Derives N F ∧ SelectedOutputFacts owned ∅ O.strictClocks σ P α k H Er F ∧
      F.current.guards ⊆ N.guards ∪ strictBoundaryGuards O.strictClocks ∧
      ∀ (hk : k.val < P.size) (M : Section3.StateForm Clock Var), F.nextPart = some M →
        Nonempty (InputOrigins σ P
          (ClockResetSet.elapse (F.current.resets.apply α) (STLTableau.Judgement.duration P ⟨k.val,hk⟩))
          ⟨k.val+1,by omega⟩ M) := by
  obtain ⟨J,W,owned,H,Er,F,T,hnil,hInput,hNext,hFacts,hGuards,hSuccessor⟩ :=
    O.nonempty_selected_origin_step hne
  exact ⟨J,W,owned,H,Er,F,T,hnil,hInput,hNext,.resolved T.realize hInput hFacts.1 hFacts.2.1,
    hFacts,hGuards,hSuccessor⟩
end InputOrigins
end STLTableau.Section4.Finiteness
