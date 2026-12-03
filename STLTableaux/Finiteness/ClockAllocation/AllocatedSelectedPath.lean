import STLTableaux.Finiteness.ClockAllocation.SelectedAlphaStep
import STLTableaux.Finiteness.Derivation.AtomicProjectionSemantics

/-! Free-safe derivation certificates, supported permutations, and clock-support bounds. -/
namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock]

/-- Records a resolution and safe normalizations of its input, full output, and erased output. -/
structure ResolvedCertificate (N : Section3.StateForm Clock Var) (F : Section3.TransitionForm Clock Var) where
  input : MixedJ Clock Var
  full : MixedJ Clock Var
  erased : MixedJ Clock Var
  resolves : Resolve input full erased
  input_safe : SafeNormalization input (.ofState N)
  full_safe : SafeNormalization full F
  erased_safe : SafeNormalization erased F.atomicProjection

omit [DecidableEq Clock] in
theorem ofState_support (N : Section3.StateForm Clock Var) :
    (Section3.TransitionForm.ofState N).allClocks=stateClockSupport N := by
  rw [transition_support_eq]
  exact Set.union_empty _

omit [DecidableEq Clock] in
theorem next_whole_support {F : Section3.TransitionForm Clock Var}
    {M : Section3.StateForm Clock Var} (hn : F.nextPart=some M) :
    (Section3.TransitionForm.ofState M).allClocks ⊆ F.allClocks := by
  rw [ofState_support,transition_support_eq,hn]
  exact Set.subset_union_right

end STLTableau.Section4.Finiteness
