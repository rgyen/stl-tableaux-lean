/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Automata.Translation.RawCanonicalTranslationCorrectness

namespace STLTableau.Section4.RawFiniteness
open Section3 Finiteness
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]
variable (X : Set Var) (root : Formula.NormalizedInput Var)
local notation "U" => finiteTableau (Clock := Clock) X root.val

/-- For a system execution starting in its first flow, flow-wise
well-behavedness and full-horizon observation supply the right continuity
required in Lemma 5.5(1). The property execution can start at a singleton. -/
theorem canonical_forward_of_initialFlow {Mode Label : Type*}
    {H : HybridAutomaton Mode Label Var} (hX : X.Finite)
    (vars : ∀ x ∈ rootVariables root.val, x ∈ X)
    (nonStrict : ∀ a, Formula.IsSubformula (.atom a) root.val → a.relation = .ge)
    (σ : FiniteSignal Var) (e : H.PrelimExecution σ) (full : e.ReachesHorizon)
    (_direct : e.initialState = e.start ⟨0, e.nonempty⟩) (well : e.WellBehaved root.val)
    (P : IntervalPartition σ.domain)
    (recognized : (U).recognizes Generated.labels_finite σ P) :
    let h := finiteTableau_translationReady (Clock := Clock) X root.val hX vars
    ∃ observed : (U).TableauExecution h σ.horizon σ, observed.goal :=
  (canonical_translation_correctness X root hX vars nonStrict σ).1
    (well.signalAtomRightContinuous full) P recognized

end STLTableau.Section4.RawFiniteness
