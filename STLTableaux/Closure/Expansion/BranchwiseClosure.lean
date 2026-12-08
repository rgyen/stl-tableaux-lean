import STLTableaux.Closure.Expansion.BranchwiseExpansion
import STLTableaux.Closure.Support.BranchFreeClocks

/-! Paths of expansions at predicates in the current transition form. -/
namespace STLTableau.Section3
variable {Clock Var : Type*}

namespace ExpansionFamily

/-- A finite sequence of single-predicate expansions, where the predicate
chosen at every edge must occur in that edge's source. -/
inductive CurrentExpansionPath
    (Step : Predicate Clock Var → TransitionForm Clock Var → TransitionForm Clock Var → Prop) :
    TransitionForm Clock Var → TransitionForm Clock Var → Prop where
  | nil (F) : CurrentExpansionPath Step F F
  | cons {p F G H} : Local.predicate p ∈ F.current.locals → Step p F G →
      CurrentExpansionPath Step G H → CurrentExpansionPath Step F H

namespace CurrentExpansionPath

variable {Step : Predicate Clock Var → TransitionForm Clock Var →
    TransitionForm Clock Var → Prop}

theorem append {F G H : TransitionForm Clock Var} (h : CurrentExpansionPath Step F G)
    (g : CurrentExpansionPath Step G H) : CurrentExpansionPath Step F H := by
  induction h with
  | nil => exact g
  | cons hp hs ht ih => exact .cons hp hs (ih g)

end CurrentExpansionPath

end ExpansionFamily

end STLTableau.Section3
