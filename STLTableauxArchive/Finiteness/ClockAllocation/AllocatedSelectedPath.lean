import STLTableauxArchive.Finiteness.Derivation.DerivationRelation
import STLTableaux.Finiteness.ClockAllocation.AllocatedSelectedPath

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}
variable [DecidableEq Clock]

def FreeDerives (N : Section3.StateForm Clock Var) (F : Section3.TransitionForm Clock Var) : Prop :=
  Derives N F ∧ F.freeClocks ⊆ N.freeClocks

theorem ResolvedCertificate.freeDerives {N : Section3.StateForm Clock Var}
    {F : Section3.TransitionForm Clock Var} (C : ResolvedCertificate N F) : FreeDerives N F :=
  ⟨.resolved C.resolves C.input_safe C.full_safe C.erased_safe,
    selected_resolution_free_subset C.resolves C.input_safe C.full_safe⟩

theorem ResolvedCertificate.rename_freeDerives {N : Section3.StateForm Clock Var}
    {F : Section3.TransitionForm Clock Var} (C : ResolvedCertificate N F) (e : Equiv.Perm Clock) :
    FreeDerives (N.rename e) (renameTransition e F) := by
  exact (ResolvedCertificate.mk (renameJudgement e C.input) (renameJudgement e C.full)
    (renameJudgement e C.erased) (C.resolves.rename e)
    (by simpa only [rename_ofState] using C.input_safe.rename e)
    (C.full_safe.rename e)
    (by simpa only [rename_atomicProjection] using C.erased_safe.rename e)).freeDerives

end STLTableau.Section4.Finiteness
