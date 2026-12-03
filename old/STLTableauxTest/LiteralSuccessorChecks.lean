import STLTableauxArchive.Automata.Translation.NormalizedInputTranslation
import STLTableauxArchive.Finiteness.LiteralSuccessor

open STLTableau STLTableau.Section4 STLTableau.Section4.Finiteness

section
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]

example (X : Set Var) (root : Formula.NormalizedInput Var)
    (F : STLTableau.Section3.TransitionForm Clock Var) (l : EdgeLabel Clock)
    (hi : (l, F) ∈ (literalInputTableau X root).initial) :
    STLTableau.Section3.ConcreteContextual.catalogue.IsClosure
      (.ofState (.ofLocal (.predicate (.plain root.val)))) F :=
  finiteLiteralRootTableau_initial_closure X root.val hi

example (X : Set Var) (root : Formula.NormalizedInput Var)
    (F G : STLTableau.Section3.TransitionForm Clock Var) (l : EdgeLabel Clock)
    (he : (F, l, G) ∈ (literalInputTableau X root).edges) :
    ∃ N, F.nextPart = some N ∧
      STLTableau.Section3.ConcreteContextual.catalogue.IsClosure (.ofState N) G :=
  finiteLiteralRootTableau_edge_closure X root.val he
end

#check finiteLiteralRootTableau_exists_minimal_state

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``LiteralDerives.ready, ``LiteralDerives.next_data,
      ``LiteralDerives.next_closure_exists,
      ``finiteLiteralRootTableau_initial_closure, ``finiteLiteralRootTableau_edge_closure,
      ``finiteLiteralRootTableau_exists_minimal_state,
      ``finiteLiteralRootTableau_exists_minimal_state_preserving] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
