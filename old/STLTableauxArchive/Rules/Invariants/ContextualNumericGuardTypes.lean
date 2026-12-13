/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableaux.Rules.Invariants.NumericGuardTypePreservation
import STLTableauxArchive.Rules.Invariants.ContextualNumericBranch

namespace STLTableau.Section3
open GuardTypeSupport
variable {Clock Var : Type*}

private theorem terminal_rename (e : Equiv.Perm Clock) (S : StateForm Clock Var) :
    Local.terminal ∈ (S.rename e).locals ↔ Local.terminal ∈ S.locals := by
  change Local.terminal ∈ Local.rename e '' S.locals ↔ _
  constructor
  · rintro ⟨l, hl, he⟩
    cases l <;> simp_all [Local.rename]
  · intro h
    exact ⟨.terminal, h, rfl⟩

private theorem terminal_alpha {A B : TransitionForm Clock Var} (h : A.AlphaEquivalent B) :
    TerminalFree A ↔ TerminalFree B := by
  induction h with
  | refl => rfl
  | outer F e hf =>
      cases hn : F.nextPart <;>
        simp [TerminalFree, TransitionForm.alphaOuter, StateForm.alphaReset, hn, terminal_rename]
  | next F e hf =>
      cases hn : F.nextPart <;>
        simp [TerminalFree, TransitionForm.alphaNext, StateForm.alphaReset, hn, terminal_rename]
  | symm h ih => exact ih.symm
  | trans h g ih ig => exact ih.trans ig

namespace NumericBranch

/-- Numeric propagation needs guards and type judgements, not terminal truth. -/
theorem contextual_preserves_of_guardTypes [DecidableEq Clock]
    {p : Predicate Clock Var} {Λ : ClockResetSet Clock} {B : TransitionForm Clock Var}
    (hb : ConcreteContextual.catalogue.Branch p Λ B)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hi : ∀ hk : k.1 < P.size, p.Numeric (P.interval ⟨k.1,hk⟩) (Λ.apply α))
    (hs : (B.restrictLocals Local.IsMarker Local.IsMarker).nonPredicateHolds σ P α k) :
    B.EvaluatedNumeric σ P α k := by
  obtain ⟨R, A, hR, ha, rfl⟩ := hb
  rcases raw_shape hR with hf | hn
  · have hf' : TerminalFree (A.underReset Λ) := (terminal_alpha ha).2 hf
    exact contextual_preserves ⟨R, A, hR, ha, rfl⟩ σ P α k hi
      (full_of_guardTypes _ hf' σ P α k hs)
  · exact (A.underReset_numeric Λ σ P α k).2
      ((ha.evaluatedNumeric σ P (Λ.apply α) k).2 (hn σ P (Λ.apply α) k))

end NumericBranch

end STLTableau.Section3
