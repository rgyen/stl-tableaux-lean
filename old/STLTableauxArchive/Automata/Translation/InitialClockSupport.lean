import STLTableauxArchive.Automata.Translation.Support.InitialClockSupport
import STLTableauxArchive.Finiteness.ClockAllocation.AllocatedSelectedPath

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

variable [DecidableEq Clock]

/-- The selected free-safe construction supplies the closure premise.
This does not claim that every edge of the larger `Derives` graph is free-safe. -/
theorem freeDerives_closed_initial {N : Section3.StateForm Clock Var}
    {F : Section3.TransitionForm Clock Var} (h : FreeDerives N F)
    (hn : N.freeClocks = ∅) : F.freeClocks = ∅ :=
  Set.eq_empty_of_subset_empty (hn ▸ h.2)

end STLTableau.Section4.Finiteness
