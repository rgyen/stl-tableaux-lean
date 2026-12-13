/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.ClockAllocation.AllocatedSelectedPath
import STLTableauxArchive.Finiteness.ClockAllocation.AllocatedPathPermutation
import STLTableaux.Finiteness.Inventory.Subgraph

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock]

/-- Finite-partition recursion with the actual input injection carried across
successors. The caller supplies actual resolved steps, not a chosen path. -/
theorem allocated_path_of_resolved_steps
    (X : Set Var) (Q : Finset Clock) (L : ℕ)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (Inv : ClockValuation Clock → STLTableau.Judgement.Position P → Section3.StateForm Clock Var → Prop)
    (select : ∀ α k N, Inv α k N →
      ∃ (F : Section3.TransitionForm Clock Var) (U : Finset Clock) (C : ResolvedCertificate N F),
        F.holds σ P α k ∧ F.current.locals_finite.toFinset.card ≤ L ∧
        (Section3.TransitionForm.ofState N).allClocks_finite.toFinset ⊆ U ∧
        F.allClocks ⊆ (U : Set Clock) ∧ U.card ≤ Q.card ∧
        ∀ M, F.nextPart=some M → ∀hk : k.1<P.size,
          Inv (ClockResetSet.elapse (F.current.resets.apply α)
            (STLTableau.Judgement.duration P ⟨k.1,hk⟩)) ⟨k.1+1,by omega⟩ M)
    (α β : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (N : Section3.StateForm Clock Var) (hInv : Inv α k N)
    (e0 : Equiv.Perm Clock)
    (hMap : ∀ c∈(Section3.TransitionForm.ofState N).allClocks,e0 c∈Q)
    (hAgree : ∀ c∈N.freeClocks,β (e0 c)=α c) :
    ∃ p : Path Clock (Section3.TransitionForm Clock Var),
      p.run (JudgementTableau.tableau X (Q : Set Clock) (N.rename e0) FreeDerives) ∧
      p.accepting (JudgementTableau.tableau X (Q : Set Clock) (N.rename e0) FreeDerives) ∧
      (JudgementTableau.fullTrace p).holds σ P β k ∧
      Subgraph.AllStates {F | F.allClocks ⊆ (Q : Set Clock) ∧
        F.current.locals_finite.toFinset.card ≤ L} p := by
  classical
  let root := N.rename e0
  have main : ∀n : ℕ, ∀ (j : STLTableau.Judgement.Position P)
      (a b : ClockValuation Clock) (M : Section3.StateForm Clock Var),
      P.size-j.1=n → Inv a j M → ∀e0 : Equiv.Perm Clock,
      (∀c∈(Section3.TransitionForm.ofState M).allClocks,e0 c∈Q) →
      (∀c∈M.freeClocks,b (e0 c)=a c) →
      ∃ p : Path Clock (Section3.TransitionForm Clock Var),
        FreeDerives (M.rename e0) p.firstState ∧ p.firstIncoming=JudgementTableau.incoming p.firstState ∧
        p.accepting (JudgementTableau.tableau X (Q : Set Clock) root FreeDerives) ∧
        (JudgementTableau.fullTrace p).holds σ P b j ∧
        Subgraph.AllStates {F | F.allClocks ⊆ (Q : Set Clock) ∧
          F.current.locals_finite.toFinset.card ≤ L} p := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j a b M hn hI e0 hm ha
      obtain ⟨F,U,C,hF,hL,hU,hFU,hCard,hNext⟩ := select a j M hI
      obtain ⟨e,he,he0⟩ := extend_supported_permutation
        (Section3.TransitionForm.ofState M).allClocks_finite.toFinset U Q hU hCard e0
        (fun c hc=>hm c ((Set.Finite.mem_toFinset _).1 hc))
      have hEq : M.rename e=M.rename e0 := by
        apply state_rename_congr
        intro c hc
        apply he0 c
        exact (Set.Finite.mem_toFinset _).2 (by rw [ofState_support]; exact hc)
      have ha' : ∀c∈M.freeClocks,b (e c)=a c := by
        intro c hc
        have hs : c∈stateClockSupport M := by
          rcases hc with hg | ⟨hl,_⟩
          · exact Or.inl (Or.inl hg)
          · exact Or.inl (Or.inr hl)
        have heq := he0 c ((Set.Finite.mem_toFinset _).2 (by rw [ofState_support]; exact hs))
        rw [heq]
        exact ha c hc
      let G := renameTransition e F
      have hD : FreeDerives (M.rename e0) G := by rw [←hEq]; exact C.rename_freeDerives e
      have hG : G.holds σ P b j := resolved_rename_holds C.resolves C.input_safe C.full_safe e σ P a b j ha' hF
      have hGood : G.allClocks⊆(Q : Set Clock) ∧ G.current.locals_finite.toFinset.card≤L := by
        constructor
        · rw [renamed_whole_support]
          rintro c ⟨d,hd,rfl⟩
          exact he d (hFU hd)
        · rw [renamed_local_card]
          exact hL
      cases hnext : F.nextPart with
      | none =>
          have hg : G.nextPart=none := by simp [G,renameTransition,hnext]
          refine ⟨.last (JudgementTableau.incoming G) G,hD,rfl,?_,?_,hGood⟩
          · exact ⟨⟨M.rename e0,hD⟩,hg⟩
          · exact hG.1
      | some M' =>
          have hj : j.1<P.size := by
            by_contra hnot
            have hh := hF.2
            simp only [hnext,dif_neg hnot] at hh
          let j' : STLTableau.Judgement.Position P := ⟨j.1+1,by omega⟩
          let a' := ClockResetSet.elapse (F.current.resets.apply a) (STLTableau.Judgement.duration P ⟨j.1,hj⟩)
          let b' := ClockResetSet.elapse (G.current.resets.apply b) (STLTableau.Judgement.duration P ⟨j.1,hj⟩)
          have hm' : ∀c∈(Section3.TransitionForm.ofState M').allClocks,e c∈Q := by
            intro c hc
            exact he c (hFU (next_whole_support hnext hc))
          have ha'' : ∀c∈M'.freeClocks,b' (e c)=a' c :=
            renamed_successor_agreement hnext C.freeDerives.2 e e a b _ ha' (fun _ _=>rfl)
          obtain ⟨tail,htD,htIn,htA,htTrace,htGood⟩ :=
            ih (P.size-j'.1) (by dsimp [j']; omega) j' a' b' M' rfl
              (hNext M' hnext hj) e hm' ha''
          have hg : G.nextPart=some (M'.rename e) := by simp [G,renameTransition,hnext]
          refine ⟨.step (JudgementTableau.incoming G) G tail,hD,rfl,?_,?_,hGood,htGood⟩
          · refine ⟨⟨⟨M.rename e0,hD⟩,htA.1,?_⟩,htA.2⟩
            exact ⟨⟨M.rename e0,hD⟩,⟨M'.rename e,htD⟩,M'.rename e,hg,htD,htIn⟩
          · change G.current.holds σ P b j ∧ (if hk : j.1<P.size then _ else False)
            exact ⟨hG.1,by simpa only [dif_pos hj,JudgementTableau.fullTrace,Path.trace,Trace.holds,JudgementTableau.incoming,b',j'] using htTrace⟩
  obtain ⟨p,hD,hIn,hA,hTrace,hGood⟩ := main (P.size-k.1) k α β N rfl hInv e0 hMap hAgree
  refine ⟨p,⟨hA.1,?_⟩,hA,hTrace,hGood⟩
  exact ⟨hD,hIn⟩
end STLTableau.Section4.Finiteness
