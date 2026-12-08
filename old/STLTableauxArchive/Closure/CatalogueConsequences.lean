/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Closure.Correctness.FaithfulClosureSoundness
import STLTableauxArchive.Closure.NumericProjection

/-! Existence and numeric consequences for an abstract closure catalogue. -/

namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace ClosureCatalogue

/-- Finite-component counting turns any nonempty family of closed extensions
into a genuinely minimal closure. This theorem does not assume a closure. -/
theorem exists_minimal_closed_extension (E : ClosureCatalogue Clock Var)
    (Φ : TransitionForm Clock Var)
    (hex : ∃ U, SyntacticallySubsumed Φ U ∧ E.IsClosed U) : ∃ U, E.IsClosure Φ U := by
  classical
  let Q : ℕ → Prop := fun n => ∃ U : TransitionForm Clock Var,
    U.componentCount = n ∧ SyntacticallySubsumed Φ U ∧ E.IsClosed U
  have hQ : ∃ n, Q n := by
    obtain ⟨U, hu, hc⟩ := hex
    exact ⟨U.componentCount, U, rfl, hu, hc⟩
  obtain ⟨U, hn, hu, hc⟩ := Nat.find_spec hQ
  refine ⟨U, hu, hc, ?_⟩
  intro Θ hext hclosed hsub
  have hmin : Nat.find hQ ≤ Θ.componentCount := Nat.find_min' hQ ⟨Θ, rfl, hext, hclosed⟩
  have heq : Θ.componentCount = U.componentCount := by
    have := hsub.componentCount_le
    omega
  have hEq := hsub.eq_of_componentCount_eq heq
  subst Θ
  exact SyntacticallySubsumed.refl U

theorem exists_satisfied_minimal_below (E : ClosureCatalogue Clock Var)
    {Φ U : TransitionForm Clock Var} (hu : SyntacticallySubsumed Φ U) (hc : E.IsClosed U)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) (hs : U.holds σ P α k) :
    ∃ V, E.IsClosure Φ V ∧ SyntacticallySubsumed V U ∧ V.holds σ P α k := by
  obtain ⟨V, hV, hVU⟩ := E.exists_minimal_closed_extension_below hu hc
  exact ⟨V, hV, hVU, hVU.sound σ P α k hs⟩

end ClosureCatalogue
end STLTableau.Section3

namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace ClosureCatalogue

/-- Minimality propagates all non-past numeric clauses using guards alone.
The local preservation hypothesis is a rule contract, not closure existence
or a predicate-truth assumption. -/
theorem minimal_closure_numeric (E : ClosureCatalogue Clock Var)
    (preserve : ∀ {p Λ B}, E.Branch p Λ B →
      ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
        (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P),
      (∀ hk : k.1 < P.size, p.Numeric (P.interval ⟨k.1,hk⟩) (Λ.apply α)) →
      B.nonPredicateHolds σ P α k → B.EvaluatedNumeric σ P α k)
    {anchor F : TransitionForm Clock Var} (hc : E.IsClosure anchor F)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hi : anchor.EvaluatedNumeric σ P α k)
    (hs : F.nonPredicateHolds σ P α k) : F.EvaluatedNumeric σ P α k := by
  have hanchor := hc.extension.numericProjectionTarget σ P α k hi
  have hclosed : E.IsClosed (F.numericProjection σ P α k) := by
    intro p hp
    obtain ⟨hpF, hpn⟩ := hp
    rcases hc.closed p hpF with hn | ⟨B, hb, hB⟩
    · exact Or.inl hn
    · have hBn := preserve hb σ P α k hpn (hB.nonPredicateHolds σ P α k hs)
      exact Or.inr ⟨B, hb, hB.numericProjectionTarget σ P α k hBn⟩
  have heq := E.minimal_restriction_eq hc _ _ hanchor hclosed
  change F = F.numericProjection σ P α k at heq
  have hn := F.numericProjection_numeric σ P α k
  rw [← heq] at hn
  exact hn

end ClosureCatalogue
end STLTableau.Section3

namespace STLTableau.Section3.ClosureCatalogue
variable {Clock Var : Type*}

/-- A literal minimal closure of a state form cannot keep a next part when
its current part is already rule-closed without that next part. -/
theorem IsClosure.nextPart_eq_none_of_current_closed
    {E : ClosureCatalogue Clock Var} {N : StateForm Clock Var}
    {F : TransitionForm Clock Var} (hc : E.IsClosure (.ofState N) F)
    (hcurrent : E.IsClosed (.ofState F.current)) : F.nextPart = none := by
  have hlow : SyntacticallySubsumed (.ofState N) (.ofState F.current) :=
    ⟨hc.extension.current, hc.extension.outerFresh, by intro M hm; cases hm⟩
  have href := SyntacticallySubsumed.refl (.ofState F.current)
  have hdrop : SyntacticallySubsumed (.ofState F.current) F :=
    ⟨href.current, href.outerFresh, by intro M hm; cases hm⟩
  have hback := hc.minimal _ hlow hcurrent hdrop
  cases hn : F.nextPart with
  | none => rfl
  | some M =>
      obtain ⟨K, hK, _⟩ := hback.next M hn
      cases hK

/-- A satisfied terminal state form has no interval predicates, so it is
its own literal closure. No interval or invariant at the terminal is invented. -/
theorem terminal_state_is_own_closure (E : ClosureCatalogue Clock Var)
    (S : StateForm Clock Var) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hk : k.1 = P.size) (hs : S.holds σ P α k) :
    E.IsClosure (TransitionForm.ofState S) (TransitionForm.ofState S) := by
  apply IsClosure.self
  intro p hp
  have hf := hs.2 (Local.predicate p) hp
  have hnot : ¬ k.1 < P.size := by omega
  simp only [Local.holds, Local.toJudgement, Judgement.holds, dif_neg hnot] at hf

end STLTableau.Section3.ClosureCatalogue
