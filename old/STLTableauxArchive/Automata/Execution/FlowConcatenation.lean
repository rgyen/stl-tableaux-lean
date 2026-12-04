import STLTableaux.Automata.Execution.FlowConcatenation
import STLTableauxArchive.Automata.Translation.PrelimStateGoal
import STLTableauxArchive.Automata.Execution.PrelimFlowComposition

namespace STLTableau.HybridAutomaton
variable {Mode Label Var : Type*}

def FlowAdd (H : HybridAutomaton Mode Label Var) : Prop :=
  ∀ (q : Mode) (v v₁ v₂ : Var → ℝ) (r s : NNReal),
    H.flow (q, v) r v₁ → H.flow (q, v₁) s v₂ → H.flow (q, v) (r + s) v₂

namespace ContinuousStep

theorem concat_visits_left (r s : NNReal)
    (γ : Set.Icc (0 : ℝ) r → Var → ℝ) (δ : Set.Icc (0 : ℝ) s → Var → ℝ)
    (t : Set.Icc (0 : ℝ) r) :
    ∃ u, concatCurve r s γ δ u = γ t :=
  ⟨_, concatCurve_left r s γ δ t⟩

theorem concat_visits_right (r s : NNReal)
    (γ : Set.Icc (0 : ℝ) r → Var → ℝ) (δ : Set.Icc (0 : ℝ) s → Var → ℝ)
    (join : γ ⟨r, by simp⟩ = δ ⟨0, by simp⟩) (t : Set.Icc (0 : ℝ) s) :
    ∃ u, concatCurve r s γ δ u = δ t :=
  ⟨_, concatCurve_right r s γ δ join t⟩

end ContinuousStep

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``ContinuousStep.concat, ``ContinuousStep.concatCurve_left,
      ``ContinuousStep.concatCurve_right, ``ContinuousStep.concat_visits_left,
      ``ContinuousStep.concat_visits_right] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do throwError "{name} uses unexpected axiom {ax}"

end STLTableau.HybridAutomaton

namespace STLTableau.Section4.Tableau
variable {Clock Var State : Type*} (T : Tableau Clock Var State)

theorem prelim_flowAdd (h : T.TranslationReady) (τ : ℝ) :
    (T.prelimAutomaton h τ).FlowAdd := T.prelim_flow_add h τ

end STLTableau.Section4.Tableau
