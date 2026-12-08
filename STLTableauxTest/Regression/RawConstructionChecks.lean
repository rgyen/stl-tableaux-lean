/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Tableau.Construction.RawGeneratorPath

namespace STLTableau.Section4.RawConstructionChecks
open Section3

/-- Countably infinite Nat clocks suffice, with one run for all initial
valuations on any finite signal and partition. -/
example (σ : FiniteSignal Unit) (P : IntervalPartition σ.domain) :
    (Generated.closureTableau (ConcreteMixed.catalogue (Clock := Nat)) Set.univ Set.univ
      (Section3.StateForm.ofLocal (.predicate (.plain Formula.truth)))).recognizes
      Generated.labels_finite σ P := by
  apply RawGenerated.recognizes_of_formula Set.univ Set.univ Formula.truth .truth σ P
  · intro i ψ hψ
    cases hψ
    intro u v hu hv
    rfl
  · trivial

/-- Both temporal kinds exercise fresh clock introduction, including repeated
closures along successor intervals. Stability/satisfaction are for this root. -/
def temporalRoot : Formula Unit :=
  Formula.and (Formula.always (.unbounded 0) Formula.truth)
    (Formula.eventually (.unbounded 0) Formula.truth)

theorem temporalRoot_ready : temporalRoot.MixedReady :=
  .and (.always _ .truth) (.eventually _ .truth)

example (σ : FiniteSignal Unit) (P : IntervalPartition σ.domain)
    (stable : σ.StablePartition temporalRoot P)
    (holds : σ.Satisfies temporalRoot ⟨0, le_rfl, σ.horizon_pos⟩) :
    (Generated.closureTableau (ConcreteMixed.catalogue (Clock := Nat)) Set.univ Set.univ
      (Section3.StateForm.ofLocal (.predicate (.plain temporalRoot)))).recognizes
      Generated.labels_finite σ P :=
  RawGenerated.recognizes_of_formula Set.univ Set.univ temporalRoot temporalRoot_ready
    σ P stable holds

/-- The raw accepting-path result exposes a literal construction certificate
at every state, rather than only an alpha-equivalent source. -/
example {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]
    (X : Set Var) (Q : Set Clock) (S : Section3.StateForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) (ready : S.Ready)
    (sep : RawClosure.separated S) (stable : S.UnderlyingStable σ P)
    (inv : S.EvaluatedInvariant σ P α k) (holds : S.holds σ P α k) :
    ∃ p : Path Clock (ClosureState Clock Var),
      p.accepting (Generated.closureTableau ConcreteMixed.catalogue X Q S) ∧
      p.fullTrace.holds σ P α k ∧ RawGenerated.AllCertified p := by
  obtain ⟨p, _, _, ha, hh, hc⟩ :=
    RawGenerated.generator_path_exists X Q S σ P α k S ready sep stable inv holds
  exact ⟨p, ha, hh, hc⟩

end STLTableau.Section4.RawConstructionChecks
