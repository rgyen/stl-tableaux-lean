/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Automata.Translation.RootAutomata
import STLTableauxArchive.Automata.Translation.InitialClockSupport
import STLTableauxArchive.Closure.Catalogue.FaithfulContextualCatalogue
import STLTableauxArchive.Closure.Support.ClosureGuardSupport

namespace STLTableau.Section3
variable {Clock Var : Type*}

theorem ConcreteContextual.branch_current_guards_empty [DecidableEq Clock]
    {p : Predicate Clock Var} {Λ : ClockResetSet Clock} {B : TransitionForm Clock Var}
    (hb : ConcreteContextual.catalogue.Branch p Λ B) : B.current.guards = ∅ := by
  obtain ⟨R, A, hr, ha, rfl⟩ := hb
  exact ha.current_guards.trans (FaithfulClosure.mixed_branch_currentGuards_empty hr)

theorem ConcreteContextual.closure_current_guards_eq [DecidableEq Clock]
    {Φ U : TransitionForm Clock Var}
    (hc : ConcreteContextual.catalogue.IsClosure Φ U) :
    U.current.guards = Φ.current.guards :=
  hc.current_guards_eq (fun _ _ _ hb => branch_current_guards_empty hb)

end STLTableau.Section3

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock]

/-- Even arbitrary original closures introduce no current guards. Resolved
derivations have the stronger free-clock support property. -/
theorem derives_closed_input_guards_empty {N : Section3.StateForm Clock Var}
    {F : Section3.TransitionForm Clock Var} (hd : Derives N F)
    (hn : N.freeClocks = ∅) : F.current.guards = ∅ := by
  cases hd with
  | original hc _ =>
    rw [ConcreteContextual.closure_current_guards_eq hc]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro g hg
    have hf : g.clock ∈ N.freeClocks := Or.inl ⟨g, hg, rfl⟩
    simp only [hn, Set.mem_empty_iff_false] at hf
  | resolved hd hi hf _ =>
    exact closed_initial_guards_empty F
      (Set.eq_empty_of_subset_empty (hn ▸ selected_resolution_free_subset hd hi hf))

theorem finiteRootTableau_initial_guards_empty [Infinite Clock]
    (X : Set Var) (root : Formula Var) (e : EdgeLabel Clock × Section3.TransitionForm Clock Var)
    (he : e ∈ (finiteRootTableau (Clock := Clock) X root).initial) : e.1.guards = ∅ := by
  rw [he.1.2]
  apply derives_closed_input_guards_empty he.1.1
  simp [Section3.StateForm.freeClocks, Section3.StateForm.guardClocks,
    Section3.StateForm.localClocks, Section3.StateForm.ofLocal,
    Section3.Local.freeClocks, Section3.Local.toJudgement, Section3.Judgement.freeClocks]

end STLTableau.Section4.Finiteness
