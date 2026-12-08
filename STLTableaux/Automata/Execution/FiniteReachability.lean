/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Automata.Execution.HybridAutomata

namespace STLTableau.HybridAutomaton
variable {Mode Label Var : Type*} (H : HybridAutomaton Mode Label Var)

/-- Ordinary finite reachability with no signal, segmentation, or acceptance witness. -/
def FiniteStep (a b : H.State) : Prop :=
  H.DiscreteStep a b ∨ ∃ r : NNReal, 0 < r ∧ ∃ γ, H.ContinuousStep a b r γ

/-- Allowing zero-duration continuous steps gives the same ordinary paths
between states, since their two endpoints are evaluations at the same time. -/
theorem finite_iff_including_zero (a b : H.State) :
    Relation.ReflTransGen H.FiniteStep a b ↔
      Relation.ReflTransGen (fun s t => H.DiscreteStep s t ∨
        ∃ (r : NNReal) (γ : HybridFlow.Curve Var r), H.ContinuousStep s t r γ) a b := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ step ih =>
      rcases step with live | ⟨r, _, γ, flow⟩
      · exact ih.tail (Or.inl live)
      · exact ih.tail (Or.inr ⟨r, γ, flow⟩)
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ step ih =>
      rcases step with live | ⟨r, γ, flow⟩
      · exact ih.tail (Or.inl live)
      · by_cases zero : r = 0
        · subst r
          have same := Subtype.ext (Prod.ext flow.1 (flow.2.1.symm.trans flow.2.2.1))
          exact same ▸ ih
        · exact ih.tail (Or.inr ⟨r, lt_of_le_of_ne bot_le (Ne.symm zero), γ, flow⟩)

def FiniteGoalReachable (goal : Set H.State) : Prop :=
  ∃ a b : H.State, a.val ∈ H.initial ∧ Relation.ReflTransGen H.FiniteStep a b ∧ b ∈ goal

end STLTableau.HybridAutomaton
