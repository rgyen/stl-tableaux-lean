/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableauxArchive.Automata.Execution.PrelimExecution
import STLTableaux.Automata.Execution.BoundedZeroTimeExtension
import STLTableaux.Automata.Translation.CanonicalTableauExecution
import Batteries.Tactic.OpenPrivate

/-! Execution prefix variants and consequences of the canonical translation. -/

namespace STLTableau.HybridAutomaton
variable {Mode Label Var : Type*} (H : HybridAutomaton Mode Label Var)

/-- Prefix-language preservation, including early goal witnesses. -/
theorem boundedZeroTimeExtension_prefix_iff (n : ℕ) (σ : FiniteSignal Var) :
    (H.boundedZeroTimeExtension n).IsPrelimPrefix σ ↔ H.IsPrelimPrefix σ :=
  ⟨fun ⟨e⟩ => ⟨e.unfoldZeroTimeExtension H n⟩,
    fun ⟨e⟩ => ⟨e.inZeroTimeExtension H n⟩⟩

/-- A bounded system witness starts with its first flow and each subsequent
block is realized by one shortcut. The full projected signal is unchanged. -/
theorem PrelimExecution.exists_bounded_startWithFlow {σ : FiniteSignal Var}
    (e : H.PrelimExecution σ) (n : ℕ)
    (bound : ∀ (i : Fin e.count) (hi : i.val + 1 < e.count),
      H.BoundedZeroTime n (e.finish i) (e.start ⟨i.val + 1, hi⟩)) :
    let K := H.withInitialJumpClosure.boundedZeroTimeExtension n
    ∃ w : K.PrelimExecution σ,
      (w.ReachesHorizon ↔ e.ReachesHorizon) ∧
      w.initialState = w.start ⟨0, w.nonempty⟩ ∧
      ∀ (i : Fin w.count) (hi : i.val + 1 < w.count),
        K.DiscreteStep (w.finish i) (w.start ⟨i.val + 1, hi⟩) := by
  refine ⟨(e.startWithFlow H).inZeroTimeExtension H.withInitialJumpClosure n,
    Iff.rfl, rfl, ?_⟩
  intro i hi
  exact (H.withInitialJumpClosure.extension_step_iff n).mpr (Or.inr (bound i hi))

end STLTableau.HybridAutomaton

namespace STLTableau.Section4.Tableau
open Section3
variable {Clock Var State : Type*} (T : Tableau Clock Var State)
variable (h : T.TranslationReady) (τ : ℝ)
local notation "A" => T.canonicalAutomaton h τ

theorem canonicalFlow_iff_continuousStep (a b : (A).State) (r : NNReal)
    (γ : HybridFlow.Curve T.HAVar r) :
    T.CanonicalFlow h τ a.val b.val r γ ↔ (A).ContinuousStep a b r γ := Iff.rfl

end STLTableau.Section4.Tableau

namespace STLTableau.HybridAutomaton
variable {Mode Label Var : Type*}

theorem IsPrelimTrajectory.isPrefix {H : HybridAutomaton Mode Label Var}
    {σ : FiniteSignal Var} (trajectory : H.IsPrelimTrajectory σ) : H.IsPrelimPrefix σ := by
  obtain ⟨e, _⟩ := trajectory
  exact ⟨e⟩

end STLTableau.HybridAutomaton

namespace STLTableau.HybridAutomaton
variable {Mode Label Var : Type*} (H : HybridAutomaton Mode Label Var)

open private PrelimExecution.unfoldInitialJumpClosure from STLTableaux.Automata.Execution.BoundedZeroTimeExtension in
theorem initialJumpClosure_prefix_iff (σ : FiniteSignal Var) :
    H.withInitialJumpClosure.IsPrelimPrefix σ ↔ H.IsPrelimPrefix σ :=
  ⟨fun ⟨e⟩ => let ⟨out, _⟩ := PrelimExecution.unfoldInitialJumpClosure H e; ⟨out⟩,
    fun ⟨e⟩ => ⟨e.startWithFlow H⟩⟩

end STLTableau.HybridAutomaton

namespace STLTableau.Section4.Tableau.CanonicalExecution
variable {Clock Var State : Type*} {T : Tableau Clock Var State}
variable {h : T.TranslationReady} {τ : ℝ} {σ : FiniteSignal Var} (e : T.CanonicalExecution h τ σ)

theorem incoming_support (i : Fin e.n) : (e.incoming i).resets.clocks ⊆ T.clocks := by
  obtain ⟨k, hk⟩ := i
  cases k with
  | zero =>
    simpa [incoming] using h.initial_resets _ e.initial_edge
  | succ k =>
    let j : Fin (e.n - 1) := ⟨k, by omega⟩
    rw [show e.incoming ⟨k + 1, hk⟩ = (e.jump j).val by simp [incoming, j]]
    exact h.edge_resets _ (e.jump j).property.1

end STLTableau.Section4.Tableau.CanonicalExecution
