/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Automata.Translation.RawCanonicalTranslationCorrectness

/-! A completed accepting observation is preserved on every whole system
signal sharing its observed coordinates, including any observed singleton.
This does not assume that an arbitrary execution can be stopped or extended. -/

namespace STLTableau.Section4.Tableau
open Section3
variable {Clock Var State : Type*} {T : Tableau Clock Var State}
variable {h : T.TranslationReady} {τ : ℝ} {σ : FiniteSignal Var}

/-- Agreement on the completed accepting observation: before its cut,
and at a cut singleton if that point is observed by an entry. -/
def TableauExecution.SameObservedSignal (e : T.TableauExecution h τ σ)
    (η : FiniteSignal Var) : Prop :=
  ∀ (t : σ.Time) (u : η.Time), t.val = u.val →
    (t.val < e.cut ∨ ∃ i : Fin e.n, t.val = e.time i.castSucc) →
    ∀ x : T.realVariables, σ.value t x.val = η.value u x.val

/-- Keep all completed execution data; only the full signal is changed. -/
def TableauExecution.reobserve (e : T.TableauExecution h τ σ)
    (η : FiniteSignal Var) (sameHorizon : η.horizon = σ.horizon)
    (agree : e.SameObservedSignal η) : T.TableauExecution h τ η :=
  { e with
    horizon := sameHorizon.trans e.horizon
    entry_observation := by
      intro i u hu x
      let t : σ.Time := ⟨u.val, u.property.1, by rw [← sameHorizon]; exact u.property.2⟩
      exact (agree t u rfl (Or.inr ⟨i,hu⟩) x).symm.trans
        (e.entry_observation i t hu x)
    observes := by
      intro i u hu x
      let t : σ.Time := ⟨u.val, u.property.1, by rw [← sameHorizon]; exact u.property.2⟩
      have before : t.val < e.cut :=
        hu.2.trans_le (e.monotone (Fin.le_last i.succ))
      exact (agree t u rfl (Or.inl before) x).symm.trans
        (e.observes i t hu x) }

def CanonicalExecution.reobserve (e : T.CanonicalExecution h τ σ)
    (η : FiniteSignal Var) (sameHorizon : η.horizon = σ.horizon)
    (agree : e.toTableauExecution.SameObservedSignal η) : T.CanonicalExecution h τ η :=
  { toTableauExecution := e.toTableauExecution.reobserve η sameHorizon agree
    compatible := e.compatible }

theorem CanonicalExecution.reobserve_goal (e : T.CanonicalExecution h τ σ)
    (η : FiniteSignal Var) (sameHorizon : η.horizon = σ.horizon)
    (agree : e.toTableauExecution.SameObservedSignal η) :
    (e.reobserve η sameHorizon agree).goal ↔ e.goal := Iff.rfl
def CanonicalExecution.castHorizon {τ' : ℝ} (e : T.CanonicalExecution h τ σ)
    (timeEq : τ = τ') : T.CanonicalExecution h τ' σ := timeEq ▸ e

theorem CanonicalExecution.cast_goal {τ' : ℝ} (timeEq : τ = τ')
    (e : T.CanonicalExecution h τ σ) :
    (e.castHorizon timeEq).goal ↔ e.goal := by
  subst τ'
  rfl
end STLTableau.Section4.Tableau

namespace STLTableau.Section4.RawFiniteness
open Section3 Finiteness Tableau
variable {Clock Var Mode Label : Type*} [DecidableEq Clock] [Infinite Clock]

/-- Every full system signal with the same completed accepting observation
satisfies the input. No existence of a continuation is inferred from a prefix. -/
theorem formula_on_every_full_signal_extension
    (X : Set Var) (root : Formula.NormalizedInput Var) (hX : X.Finite)
    (vars : ∀ x ∈ rootVariables root.val, x ∈ X)
    (nonStrict : ∀ a, Formula.IsSubformula (.atom a) root.val → a.relation = .ge)
    (H : HybridAutomaton Mode Label Var) (σ : FiniteSignal Var)
    (e : (finiteTableau (Clock := Clock) X root.val).CanonicalExecution
      (finiteTableau_translationReady X root.val hX vars) σ.horizon σ)
    (goal : e.goal) :
    ∀ η : FiniteSignal Var, η.horizon = σ.horizon →
      H.IsPrelimTrajectory η → e.toTableauExecution.SameObservedSignal η →
      H.IsPrelimTrajectory η ∧ η.Satisfies root.val ⟨0,le_rfl,η.horizon_pos⟩ := by
  intro η horizon full agree
  let d := e.reobserve η horizon agree
  have goalD : d.goal := (e.reobserve_goal η horizon agree).mpr goal
  have result := (canonical_translation_correctness (Clock := Clock) X root hX vars nonStrict η)
  have matchHorizon : η.horizon = σ.horizon := horizon
  let d' : (finiteTableau (Clock := Clock) X root.val).CanonicalExecution
      (finiteTableau_translationReady X root.val hX vars) η.horizon η :=
    d.castHorizon matchHorizon.symm
  have goalD' : d'.goal := (CanonicalExecution.cast_goal matchHorizon.symm d).mpr goalD
  obtain ⟨P,_,recognized⟩ := result.2.2 d' goalD'
  exact ⟨full, finiteTableau_sound X root.val η P recognized⟩

run_elab do
  for ax in ← Lean.collectAxioms ``formula_on_every_full_signal_extension do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Universal full-signal extension: unexpected axiom {ax}"
end STLTableau.Section4.RawFiniteness
