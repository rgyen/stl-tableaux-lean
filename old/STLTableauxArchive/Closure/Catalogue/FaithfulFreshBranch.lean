import STLTableaux.Closure.Normalization.FaithfulUnionSemantics
import STLTableauxArchive.Closure.Residual.AlphaConversion

namespace STLTableau.Section3
variable {Clock Var : Type*}
def StateForm.alphaReset (e : Equiv.Perm Clock) (S : StateForm Clock Var) : StateForm Clock Var :=
  { S.rename e with guards := S.guards, guards_finite := S.guards_finite }

namespace TransitionForm
def alphaNext (e : Equiv.Perm Clock) (Φ : TransitionForm Clock Var) :
    TransitionForm Clock Var := { Φ with nextPart := Φ.nextPart.map (StateForm.alphaReset e) }

/-- Rename the clocks bound by the next reset while preserving the current
part and the next locals' free clocks. -/
theorem exists_fresh_next [Infinite Clock] (Φ : TransitionForm Clock Var)
    (U : Set Clock) (hU : U.Finite) :
    ∃ (e : Equiv.Perm Clock),
      (∀ N, Φ.nextPart = some N → ∀ c ∈ N.localClocks \ N.resets.clocks, e c = c) ∧
      ∀ N, (Φ.alphaNext e).nextPart = some N → Disjoint N.resets.clocks U := by
  cases hn : Φ.nextPart with
  | none => exact ⟨Equiv.refl _,by simp [hn],by simp [alphaNext,hn]⟩
  | some N =>
      obtain ⟨e,hfix,hfresh⟩ := STLTableau.exists_fresh_clock_permutation N.resets.clocks
        (N.localClocks \ N.resets.clocks) U N.resets.finite_domain
        N.localClocks_finite.sdiff hU (Set.disjoint_left.2 (fun _ hc hf => hf.2 hc))
      refine ⟨e,?_,?_⟩
      · intro M hm
        have he : M = N := Option.some.inj hm.symm
        subst M; exact hfix
      · intro M hm
        have he : M = N.alphaReset e := by simpa [alphaNext,hn] using hm.symm
        subst M
        simpa [StateForm.alphaReset,StateForm.rename] using hfresh
end TransitionForm
end STLTableau.Section3
