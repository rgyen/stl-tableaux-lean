import STLTableaux.Tableau.Construction.GeneratorPath
import STLTableaux.Semantics.Invariants.NumericInvariant

/-! Numeric invariants and full traces on scoped suffixes of closure-state paths. -/
namespace STLTableau.Section4
open Section3
variable {Clock Var : Type*}
namespace Path

def NumericAlong (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) :
    Path Clock (ClosureState Clock Var) → Prop
  | .last _ s => s.form.EvaluatedNumeric σ P α k
  | .step e s t => s.form.EvaluatedNumeric σ P α k ∧ ∀ hk : k.1 < P.size,
      NumericAlong σ P (ClockResetSet.elapse (e.resets.apply α)
        (STLTableau.Judgement.duration P ⟨k.1,hk⟩)) ⟨k.1+1,by omega⟩ t
/-- A path suffix with the clock valuation and partition position reached
by applying the preceding resets and elapsing the preceding intervals. -/
inductive ScopedSuffix {D : Set ℝ} (P : IntervalPartition D) :
    Path Clock (ClosureState Clock Var) → ClockValuation Clock → STLTableau.Judgement.Position P →
    Path Clock (ClosureState Clock Var) → ClockValuation Clock → STLTableau.Judgement.Position P → Prop
  | here (p α k) : ScopedSuffix P p α k p α k
  | next (e : EdgeLabel Clock) (s : ClosureState Clock Var)
      (t : Path Clock (ClosureState Clock Var)) (α : ClockValuation Clock)
      (k : STLTableau.Judgement.Position P) (hk : k.1 < P.size)
      {q : Path Clock (ClosureState Clock Var)} {β : ClockValuation Clock}
      {j : STLTableau.Judgement.Position P}
      (h : ScopedSuffix P t (ClockResetSet.elapse (e.resets.apply α)
        (STLTableau.Judgement.duration P ⟨k.1,hk⟩)) ⟨k.1+1,by omega⟩ q β j) :
      ScopedSuffix P (.step e s t) α k q β j

theorem NumericAlong.at_suffix (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    {p q : Path Clock (ClosureState Clock Var)} {α β : ClockValuation Clock}
    {k j : STLTableau.Judgement.Position P} (h : ScopedSuffix P p α k q β j) :
    p.NumericAlong σ P α k → q.firstState.form.EvaluatedNumeric σ P β j := by
  induction h with
  | here p α k => cases p <;> exact fun h => by first | exact h | exact h.1
  | next e s t α k hk h ih => exact fun hn => ih (hn.2 hk)

theorem fullTrace_at_suffix (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    {p q : Path Clock (ClosureState Clock Var)} {α β : ClockValuation Clock}
    {k j : STLTableau.Judgement.Position P} (h : ScopedSuffix P p α k q β j) :
    p.fullTrace.holds σ P α k → q.fullTrace.holds σ P β j := by
  induction h with
  | here => exact id
  | next e s t α k hk h ih =>
      intro hh
      change _ ∧ (if h : k.1 < P.size then _ else False) at hh
      exact ih (by simpa only [dif_pos hk,Trace.holds,Path.fullTrace] using hh.2)
end Path
end STLTableau.Section4
