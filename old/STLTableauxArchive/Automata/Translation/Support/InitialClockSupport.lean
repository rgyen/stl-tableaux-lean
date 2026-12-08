import STLTableaux.Automata.Translation.TableauAutomata
import STLTableaux.Finiteness.ClockAllocation.AllocatedSelectedPath

/-! Closed initial judgements do not inspect pre-reset clock values.
Only clocks read by the body are matched; unused negative real coordinates
are not excluded from the automaton. Closure is an explicit premise here. -/
namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var State : Type*}

theorem closed_initial_guards_empty (F : Section3.TransitionForm Clock Var)
    (hf : F.freeClocks = ∅) : F.current.guards = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro g hg
  have hc : g.clock ∈ F.freeClocks := Or.inl ⟨g, hg, rfl⟩
  simp only [hf, Set.mem_empty_iff_false] at hc

theorem closed_initial_body_reset (F : Section3.TransitionForm Clock Var)
    (hf : F.freeClocks = ∅) : F.bodyFreeClocks ⊆ F.current.resets.clocks := by
  intro c hc
  by_contra hn
  have hfree : c ∈ F.freeClocks := Or.inr ⟨hc, hn⟩
  simp only [hf, Set.mem_empty_iff_false] at hfree


end STLTableau.Section4.Finiteness
