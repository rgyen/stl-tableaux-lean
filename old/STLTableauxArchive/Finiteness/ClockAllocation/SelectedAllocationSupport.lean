import STLTableaux.Finiteness.ClockAllocation.SelectedAlphaStep
import STLTableauxArchive.Finiteness.Derivation.Selection.SelectedTreeEstimates
import STLTableauxArchive.Finiteness.Derivation.Selection.SelectedFreshClockSupport

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock]

noncomputable def SelectedTree.allocationSupport
    {E : Set (Predicate Clock Var)} {U : Set Clock} {J : MixedJ Clock Var}
    {N : Section3.StateForm Clock Var} {W : Set Clock}
    {owned : OwnedPending J N.resets W} {H Er : MixedJ Clock Var}
    (T : SelectedTree E U owned H Er) : Finset Clock :=
  (Section3.TransitionForm.ofState N).allClocks_finite.toFinset ∪ T.freshClocks.toFinset

theorem SelectedTree.allocationSupport_card
    {E : Set (Predicate Clock Var)} {U : Set Clock} {J : MixedJ Clock Var}
    {N : Section3.StateForm Clock Var} {W : Set Clock}
    {owned : OwnedPending J N.resets W} {H Er : MixedJ Clock Var}
    (T : SelectedTree E U owned H Er) (B : ℕ)
    (hi : (Section3.TransitionForm.ofState N).allClocks_finite.toFinset.card ≤ 3*B)
    (hl : T.rawLedger.length ≤ B) : T.allocationSupport.card ≤ 4*B := by
  have h := Finset.card_union_le (Section3.TransitionForm.ofState N).allClocks_finite.toFinset T.freshClocks.toFinset
  have hf := List.toFinset_card_le T.freshClocks
  rw [T.freshClocks_length] at hf
  unfold allocationSupport
  omega

theorem SelectedTree.output_support_allocation
    {E : Set (Predicate Clock Var)} {U : Set Clock} {J : MixedJ Clock Var}
    {N : Section3.StateForm Clock Var} {W : Set Clock}
    {owned : OwnedPending J N.resets W} {H Er : MixedJ Clock Var}
    (T : SelectedTree E U owned H Er) (hI : SafeNormalization J (.ofState N))
    {F : Section3.TransitionForm Clock Var} (hF : SafeNormalization H F) :
    F.allClocks ⊆ (T.allocationSupport : Set Clock) := by
  intro c hc
  have hm := T.normalized_clock_support hF hc
  rw [input_clock_support_of_safe hI] at hm
  rcases hm with hi | hf
  · exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hi)
  · exact Finset.mem_union_right _ (List.mem_toFinset.2 hf)

end STLTableau.Section4.Finiteness
