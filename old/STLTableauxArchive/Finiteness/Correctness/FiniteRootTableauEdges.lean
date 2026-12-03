import STLTableauxArchive.Finiteness.Correctness.JudgementRestrictionFiniteness
import STLTableauxArchive.Finiteness.Correctness.FiniteRootTableau

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

variable [DecidableEq Clock] [Infinite Clock]

theorem finiteRootTableau_edges_finite (X : Set Var) (root : Formula Var) :
    (finiteRootTableau (Clock := Clock) X root).edges.Finite :=
  Subgraph.judgement_restriction_edges_finite _ _ _ _ _ (finiteRootTableau_states_finite X root)

theorem finiteRootTableau_initial_finite (X : Set Var) (root : Formula Var) :
    (finiteRootTableau (Clock := Clock) X root).initial.Finite :=
  Subgraph.judgement_restriction_initial_finite _ _ _ _ _ (finiteRootTableau_states_finite X root)

theorem finiteRootTableau_final_finite (X : Set Var) (root : Formula Var) :
    (finiteRootTableau (Clock := Clock) X root).final.Finite :=
  Subgraph.judgement_restriction_final_finite _ _ _ _ _ (finiteRootTableau_states_finite X root)
end STLTableau.Section4.Finiteness
