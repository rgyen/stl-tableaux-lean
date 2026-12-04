import STLTableaux.Syntax.TransitionForms
import STLTableaux.Semantics.Invariants.Invariants

/-! Atomic projection, syntactic restriction and the local obligations of a closure catalogue. -/
namespace STLTableau.Section3
variable {Clock Var : Type*}

namespace Predicate

def formulaComplexity : Formula Var → ℕ
  | .truth | .atom _ => 0
  | .neg φ => formulaComplexity φ
  | .and φ ψ | .until _ φ ψ => formulaComplexity φ + formulaComplexity ψ + 2

def complexity : Predicate Clock Var → ℕ
  | .plain φ => formulaComplexity φ
  | .upper _ _ _ _ φ | .bounded _ _ _ _ _ _ φ => formulaComplexity φ + 1

def IsAtomic : Predicate Clock Var → Prop
  | .plain .truth | .plain (.neg .truth) | .plain (.atom _) => True
  | _ => False

/-- The invariant, for both finite and infinite timing. -/
def Invariant (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) (hk : k.1 < P.size) :
    Predicate Clock Var → Prop
  | .plain _ => True
  | .upper c b kind (.bounded I) φ => STLTableau.Invariant σ P α k hk (.upper c b kind I φ)
  | .bounded c d b q kind (.bounded I) φ =>
      STLTableau.Invariant σ P α k hk (.bounded c d b q kind I φ)
  | .upper c b kind (.unbounded a) φ =>
      UnboundedClocked.Invariant σ P α k hk (.upper c b kind a φ)
  | .bounded c d b q kind (.unbounded a) φ =>
      UnboundedClocked.Invariant σ P α k hk (.bounded c d b q kind a φ)

end Predicate

namespace TransitionForm

def restrictCurrent (Φ : TransitionForm Clock Var) (Q : Local Clock Var → Prop) :
    TransitionForm Clock Var :=
  { Φ with current := { Φ.current with
      locals := {l ∈ Φ.current.locals | Q l}
      locals_finite := Φ.current.locals_finite.subset (fun _ h => h.1) } }

def KeepAtomic : Local Clock Var → Prop
  | .predicate p => p.IsAtomic
  | _ => True

def atomicProjection (Φ : TransitionForm Clock Var) : TransitionForm Clock Var :=
  Φ.restrictCurrent KeepAtomic

end TransitionForm

theorem SyntacticallySubsumed.restrictTarget {Φ Ψ : TransitionForm Clock Var}
    (h : SyntacticallySubsumed Φ Ψ) (Q : Local Clock Var → Prop)
    (hkeep : ∀ l ∈ Φ.current.locals, Q l) :
    SyntacticallySubsumed Φ (Ψ.restrictCurrent Q) :=
  { h with current := { h.current with
      locals := fun l hl => ⟨h.current.locals hl, hkeep l hl⟩ } }

/-- A normalized local branch catalogue, parameterized by its admitted source
syntax. `Branch p Λ B` represents a branch of p under the enclosing reset Λ.
Its soundness contract is the Section 3 local rule theorem plus normalization. -/
structure ClosureCatalogue (Clock Var : Type*) where
  Admitted : Predicate Clock Var → Prop
  Branch : Predicate Clock Var → ClockResetSet Clock → TransitionForm Clock Var → Prop
  branch_exists : ∀ p, Admitted p → ¬ p.IsAtomic → ∀ Λ, ∃ B, Branch p Λ B
  branch_reduced : ∀ {p Λ B}, Branch p Λ B → ∀ q,
    Local.predicate q ∈ B.current.locals → q.complexity < p.complexity
  branch_sound : ∀ {p Λ B}, Branch p Λ B →
    ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
      (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) (hk : k.1 < P.size),
      p.Invariant σ P (Λ.apply α) k hk → B.holds σ P α k →
        p.holds σ (P.interval ⟨k.1, hk⟩) (Λ.apply α)

namespace ClosureCatalogue

def RuleClosedFor (E : ClosureCatalogue Clock Var) (Φ : TransitionForm Clock Var)
    (p : Predicate Clock Var) : Prop :=
  (¬ ∃ B, E.Branch p Φ.current.resets B) ∨
    ∃ B, E.Branch p Φ.current.resets B ∧ SyntacticallySubsumed B Φ

def IsClosed (E : ClosureCatalogue Clock Var) (Φ : TransitionForm Clock Var) : Prop :=
  ∀ p, Local.predicate p ∈ Φ.current.locals → E.RuleClosedFor Φ p

end ClosureCatalogue
end STLTableau.Section3
