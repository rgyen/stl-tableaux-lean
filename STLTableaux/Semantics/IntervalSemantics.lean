import STLTableaux.Syntax.Judgements

/-! Satisfaction of interval predicates and interval sequence judgements (Section 3).
Always checking points and eventuality witnesses range over the signal domain. -/
namespace STLTableau
open scoped STL
open STLTableau.IntervalPredicate
variable {Clock Var : Type*}

def predicateSatisfies (σ : FiniteSignal Var) (J : MarkedInterval)
    (α : ClockValuation Clock) : IntervalPredicate Clock Var → Prop
  | .plain φ => ∀ t : σ.Time, t.1 ∈ J → (σ, t) ⊨ φ
  | .upper c b .always I φ =>
      ∀ t : σ.Time, t.1 ∈ alwaysRegion (scope J α (.upper c b .always I φ)) I →
        (σ, t) ⊨ φ
  | .upper c b .eventually I φ =>
      ∀ t : ℝ, t ∈ scope J α (.upper c b .eventually I φ) →
        ∃ u : σ.Time, u.1 ∈ (I : TimeInterval).translate t ∧ (σ, u) ⊨ φ
  | .bounded c d b q .always I φ =>
      ∀ t : σ.Time, t.1 ∈ alwaysRegion (scope J α (.bounded c d b q .always I φ)) I →
        (σ, t) ⊨ φ
  | .bounded c d b q .eventually I φ =>
      ∀ t : ℝ, t ∈ scope J α (.bounded c d b q .eventually I φ) →
        ∃ u : σ.Time, u.1 ∈ (I : TimeInterval).translate t ∧ (σ, u) ⊨ φ

notation:45 "(" σ ", " J ", " α ")" "⊨ₚᵢ" p =>
  STLTableau.predicateSatisfies σ J α p

def satisfies (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) : (k : Judgement.Position P) → Judgement Clock Var → Prop
  | k, .terminal => k.1 = P.size
  | _, .clock c r a => r.Holds (α c) a
  | k, .leftMarker m =>
      if h : k.1 < P.size then (P.interval ⟨k.1, h⟩).leftBoundary = m else m = ●
  | k, .predicate p =>
      if h : k.1 < P.size then (σ, P.interval ⟨k.1, h⟩, α) ⊨ₚᵢ p else False
  | k, .next Ψ =>
      if h : k.1 < P.size then
        satisfies σ P (ClockResetSet.elapse α (Judgement.duration P ⟨k.1, h⟩))
          ⟨k.1 + 1, by omega⟩ Ψ
      else False
  | k, .reset Λ Ψ => satisfies σ P (Λ.apply α) k Ψ
  | k, .conj Ψ₁ Ψ₂ => satisfies σ P α k Ψ₁ ∧ satisfies σ P α k Ψ₂


notation:45 "(" σ ", " P ", " α ", " k ")" "⊨ₚ" Ψ =>
  STLTableau.satisfies σ P α k Ψ

def Equivalent (Φ Ψ : Judgement Clock Var) : Prop :=
  ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P),
    satisfies σ P α k Φ ↔ satisfies σ P α k Ψ

def Implies (Φ Ψ : Judgement Clock Var) : Prop :=
  ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P),
    satisfies σ P α k Φ → satisfies σ P α k Ψ

infix:50 " ≡ₚ " => STLTableau.Equivalent
infix:50 " ⇒ₚ " => STLTableau.Implies

open STLTableau.Judgement
@[simp] theorem satisfies_terminal (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Position P) :
    ((σ, P, α, k) ⊨ₚ (∗ : Judgement Clock Var)) ↔ k.1 = P.size := Iff.rfl

@[simp] theorem satisfies_conj (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Position P) (Φ Ψ : Judgement Clock Var) :
    ((σ, P, α, k) ⊨ₚ (Φ ∧ⱼ Ψ)) ↔
      ((σ, P, α, k) ⊨ₚ Φ) ∧ ((σ, P, α, k) ⊨ₚ Ψ) := Iff.rfl

end STLTableau
