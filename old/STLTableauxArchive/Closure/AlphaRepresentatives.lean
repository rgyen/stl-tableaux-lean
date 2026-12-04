/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Closure.Normalization.AlphaFreeClocks
import STLTableaux.Closure.Normalization.FaithfulUnion

/-! Fresh alpha representatives for Section 3 transition forms. -/
namespace STLTableau.Section3.TransitionForm
variable {Clock Var : Type*}

theorem exists_fresh_alpha [Infinite Clock] (Φ : TransitionForm Clock Var)
    (U : Set Clock) (hU : U.Finite) :
    ∃ Φa, AlphaEquivalent Φa Φ ∧ Disjoint Φa.boundClocks U := by
  obtain ⟨e,he,hd⟩ := STLTableau.exists_fresh_clock_permutation Φ.current.resets.clocks
    (Φ.bodyFreeClocks \ Φ.current.resets.clocks) U Φ.current.resets.finite_domain
    Φ.bodyFreeClocks_finite.sdiff hU (Set.disjoint_left.2 (fun c hc hf => hf.2 hc))
  let F := Φ.alphaOuter e
  have hF : AlphaEquivalent F Φ := .outer Φ e he
  have hcurrent : Disjoint F.current.resets.clocks U := by
    simpa [F,alphaOuter,StateForm.alphaReset,StateForm.rename] using hd
  cases hn : F.nextPart with
  | none => exact ⟨F,hF,by simpa [boundClocks,hn] using hcurrent⟩
  | some N =>
      obtain ⟨d,hfix,hfresh⟩ := STLTableau.exists_fresh_clock_permutation N.resets.clocks
        (N.localClocks \ N.resets.clocks) U N.resets.finite_domain
        N.localClocks_finite.sdiff hU (Set.disjoint_left.2 (fun c hc hf => hf.2 hc))
      have hf : ∀ M, F.nextPart = some M →
          ∀ c ∈ M.localClocks \ M.resets.clocks, d c = c := by
        intro M hm
        have heq : M = N := Option.some.inj (hm.symm.trans hn)
        subst M
        exact hfix
      exact ⟨F.alphaNext d,(AlphaEquivalent.next F d hf).trans hF,
        by simpa [alphaNext,boundClocks,hn,StateForm.alphaReset,StateForm.rename]
          using hcurrent.union_left hfresh⟩

theorem exists_alpha_compatible_representatives [Infinite Clock] (Φ Ψ : TransitionForm Clock Var) :
    ∃ Φa Ψa, AlphaEquivalent Φa Φ ∧ AlphaEquivalent Ψa Ψ ∧ Φa.UnionCompatible Ψa := by
  obtain ⟨Φa,hΦ,hfreshΦ⟩ := Φ.exists_fresh_alpha Ψ.freeClocks Ψ.freeClocks_finite
  obtain ⟨Ψa,hΨ,hfreshΨ⟩ := Ψ.exists_fresh_alpha Φa.allClocks Φa.allClocks_finite
  refine ⟨Φa,Ψa,hΦ,hΨ,unionCompatible_of_boundFresh Φa Ψa ?_ hfreshΨ⟩
  apply Set.disjoint_left.2
  intro c hc hf
  rcases hf with hf | hf
  · exact Set.disjoint_left.1 hfreshΦ hc (by rwa [hΨ.freeClocks] at hf)
  · exact Set.disjoint_left.1 hfreshΨ hf (Or.inr hc)

end STLTableau.Section3.TransitionForm
