import STLTableauxArchive.Finiteness.ClockAllocation.AllocatedSelectedPath
import STLTableaux.Finiteness.Correctness.JudgementTraceFreeSupport

/-! Projection of free-safe edges and runs to the derivation tableau. -/
namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]

omit [Infinite Clock] in
/-- Forget only the extra free-safety proof on graph edges. -/
theorem freeDerives_valid_derives
    (X : Set Var) (Q : Set Clock) (root : Section3.StateForm Clock Var)
    (p : Path Clock (Section3.TransitionForm Clock Var))
    (hp : p.valid (JudgementTableau.tableau X Q root FreeDerives)) :
    p.valid (JudgementTableau.tableau X Q root Derives) := by
  induction p with
  | last e F => obtain ⟨N,h⟩ := hp; exact ⟨N,h.1⟩
  | step e F tail ih =>
    obtain ⟨N,hN⟩ := hp.1
    obtain ⟨⟨M,hM⟩,⟨K,hK⟩,I,hnext,hI,hIn⟩ := hp.2.2
    exact ⟨⟨N,hN.1⟩,ih hp.2.1,⟨⟨M,hM.1⟩,⟨K,hK.1⟩,I,hnext,hI.1,hIn⟩⟩

omit [Infinite Clock] in
theorem freeDerives_run_derives
    (X : Set Var) (Q : Set Clock) (root : Section3.StateForm Clock Var)
    (p : Path Clock (Section3.TransitionForm Clock Var))
    (hp : p.run (JudgementTableau.tableau X Q root FreeDerives)) :
    p.run (JudgementTableau.tableau X Q root Derives) :=
  ⟨freeDerives_valid_derives X Q root p hp.1,hp.2.1.1,hp.2.2⟩

omit [Infinite Clock] in
theorem freeDerives_accepting_derives
    (X : Set Var) (Q : Set Clock) (root : Section3.StateForm Clock Var)
    (p : Path Clock (Section3.TransitionForm Clock Var))
    (hp : p.accepting (JudgementTableau.tableau X Q root FreeDerives)) :
    p.accepting (JudgementTableau.tableau X Q root Derives) :=
  ⟨freeDerives_valid_derives X Q root p hp.1,hp.2⟩

end STLTableau.Section4.Finiteness
