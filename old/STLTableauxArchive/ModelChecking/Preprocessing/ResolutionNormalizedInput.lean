import STLTableaux.ModelChecking.Preprocessing.NormalizedInputBranches

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

/-- All finite resolution constructors preserve the normalized input grammar in
both outputs. This does not yet address arbitrary minimal closures or graph
reachability through normalized states. -/
theorem Resolve.normalizedReady [DecidableEq Clock] {J H A : MixedJ Clock Var}
    (hd : Resolve J H A) (hi : judgementNormalizedReady J) :
    judgementNormalizedReady H ∧ judgementNormalizedReady A := by
  induction hd with
  | leaf => exact ⟨hi, hi⟩
  | conj _ _ ih ig =>
    obtain ⟨hH, hA⟩ := ih hi.1
    obtain ⟨hG, hB⟩ := ig hi.2
    exact ⟨⟨hH, hG⟩, ⟨hA, hB⟩⟩
  | reset _ _ ih => exact ih hi
  | structural he _ ih => exact ih (he.normalizedReady_iff.mp hi)
  | expandCtx hb _ _ _ ih =>
    obtain ⟨hH, hA⟩ := ih ⟨hb.normalizedReady hi.1, hi.2⟩
    exact ⟨⟨hi.1, hH⟩, hA⟩
  | expandSolo hb _ _ _ ih =>
    obtain ⟨hH, hA⟩ := ih (hb.normalizedReady hi)
    exact ⟨⟨hi, hH⟩, hA⟩
  | boundaryRequired _ _ _ ih =>
    exact ih ⟨hi.1.1, trivial, (withBoundaryGuard_normalizedReady _ _ _).mpr hi.2.2⟩
  | boundaryOptional _ _ _ ih =>
    exact ih ⟨hi.1, trivial, (withBoundaryGuard_normalizedReady _ _ _).mpr hi.2.2⟩
  | unusedReset _ _ _ _ _ ih => exact ih hi

end STLTableau.Section4.Finiteness
