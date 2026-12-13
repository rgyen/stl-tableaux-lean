import STLTableaux.Automata.Execution.PrelimExecution

/-! Idle transitions shared by parallel automaton constructions. -/
namespace STLTableau.HybridAutomaton
variable {Mode₁ Label₁ Var₁ Mode₂ Label₂ Var₂ : Type*}

def IdleEdge (H : HybridAutomaton Mode₁ Label₁ Var₁)
    (q : Mode₁) (l : Option Label₁) (q' : Mode₁) : Prop :=
  match l with
  | none => q = q'
  | some l => (q, l, q') ∈ H.edge

def IdleJump (H : HybridAutomaton Mode₁ Label₁ Var₁) (l : Option Label₁)
    (s s' : Mode₁ × (Var₁ → ℝ)) : Prop :=
  match l with
  | none => s = s'
  | some l => ∃ e : {e // e ∈ H.edge}, e.val = (s.1, l, s'.1) ∧ H.jump e s s'

theorem IdleJump.step_or_eq (H : HybridAutomaton Mode₁ Label₁ Var₁)
    (l : Option Label₁) {a b : H.State} (jump : H.IdleJump l a.val b.val) :
    H.DiscreteStep a b ∨ a = b := by
  cases l with
  | none => exact Or.inr (Subtype.ext jump)
  | some l =>
    obtain ⟨e, he, hj⟩ := jump
    exact Or.inl ⟨e, congrArg Prod.fst he,
      congrArg (fun x => x.2.2) he, hj⟩

end STLTableau.HybridAutomaton
