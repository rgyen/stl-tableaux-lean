/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Closure.Normalization.AlphaFreeClocks
import STLTableaux.Closure.Expansion.BranchwiseUnion
import STLTableauxArchive.Closure.Expansion.FaithfulPExpansionProvenance
import STLTableauxArchive.Closure.FaithfulPExpansion

/-! Current and next locals and free-clock support for contextual expansions. -/
namespace STLTableau.Section3.ConcreteContextual
variable {Clock Var : Type*}

/-- Minimality in the proof of Lemma 4.19. Every new current predicate
belongs to a branch for `p` that is subsumed by the target. -/
theorem pExpansion_new_current_witness [DecidableEq Clock]
    {p q : Predicate Clock Var} {F G : TransitionForm Clock Var}
    (hexp : catalogue.PExpansion p F G)
    (hq : Local.predicate q ∈ G.current.locals)
    (hqnew : Local.predicate q ∉ F.current.locals) :
    ∃ B, catalogue.Branch p G.current.resets B ∧
      SyntacticallySubsumed B G ∧ Local.predicate q ∈ B.current.locals := by
  classical
  rcases hexp with ⟨_,rfl⟩ | ⟨hopen,hext,hclosed,hminimal⟩
  · exact (hqnew hq).elim
  rcases hclosed with hnone | ⟨B,hB,hBG⟩
  · exact (hnone (branch_exists_of_not_ruleClosed hopen G.current.resets)).elim
  let Q : Local Clock Var → Prop := fun l => l ∈ F.current.locals ∨ l ∈ B.current.locals
  let H := G.restrictLocals Q (fun _ => True)
  have hFH : SyntacticallySubsumed F H :=
    hext.restrictLocalsTarget Q (fun _ => True)
      (fun l hl => Or.inl hl) (by intros; trivial)
  have hBH : SyntacticallySubsumed B H :=
    hBG.restrictLocalsTarget Q (fun _ => True)
      (fun l hl => Or.inr hl) (by intros; trivial)
  have hcH : catalogue.RuleClosedFor H p := Or.inr ⟨B,hB,hBH⟩
  have hGH := hminimal H hFH hcH (G.restrictLocals_subsumed Q (fun _ => True))
  have hmem := hGH.current.locals hq
  change Local.predicate q ∈ G.current.locals ∧ Q (.predicate q) at hmem
  exact ⟨B,hB,hBG,hmem.2.resolve_left hqnew⟩

/-- Every newly introduced current predicate has strictly smaller complexity
than the predicate expanded. No stability, invariant, truth, or source-next
renaming premise is necessary for this syntactic statement. -/
theorem pExpansion_new_current_complexity [DecidableEq Clock]
    {p q : Predicate Clock Var} {F G : TransitionForm Clock Var}
    (hexp : catalogue.PExpansion p F G)
    (hq : Local.predicate q ∈ G.current.locals)
    (hqnew : Local.predicate q ∉ F.current.locals) :
    q.complexity < p.complexity := by
  obtain ⟨B,hB,_,hqb⟩ := pExpansion_new_current_witness hexp hq hqnew
  exact catalogue.branch_reduced hB q hqb

/-- Classification used when tracing an unclosed end-of-round predicate
backward through the round's successive single-predicate expansions. -/
theorem pExpansion_current_classification [DecidableEq Clock]
    {p q : Predicate Clock Var} {F G : TransitionForm Clock Var}
    (hexp : catalogue.PExpansion p F G)
    (hq : Local.predicate q ∈ G.current.locals) :
    Local.predicate q ∈ F.current.locals ∨ q.complexity < p.complexity := by
  classical
  by_cases hold : Local.predicate q ∈ F.current.locals
  · exact Or.inl hold
  · exact Or.inr (pExpansion_new_current_complexity hexp hq hold)

theorem branchwise_free_under_current_subset [DecidableEq Clock]
    {p : Predicate Clock Var} {F G : TransitionForm Clock Var}
    (hp : Local.predicate p ∈ F.current.locals)
    (h : catalogue.BranchwisePExpansion p F G) :
    G.bodyFreeClocks \ G.current.resets.clocks ⊆
      F.bodyFreeClocks \ F.current.resets.clocks := by
  rcases h.eq_union_or_identity with ⟨_, rfl⟩ | ⟨B, hb, _, rfl⟩
  · exact Set.Subset.rfl
  obtain ⟨R, A, hR, ha, rfl⟩ := hb
  have hg : A.current.guards = ∅ :=
    ha.current_guards.trans (FaithfulClosure.mixed_branch_currentGuards_empty hR)
  intro c hc
  rcases TransitionForm.unboundBody_union_subset _ _ hc with hf | hb
  · exact hf
  · have haFree := TransitionForm.freeClocks_underReset_subset A F.current.resets hg
      (Or.inr hb)
    have hcp : c ∈ (Judgement.predicate p).freeClocks :=
      ConcreteMixed.branch_freeClocks hR (ha.freeClocks ▸ haFree.1)
    exact ⟨Or.inl ⟨.predicate p, hp, hcp⟩, haFree.2⟩

variable [DecidableEq Clock]

theorem pExpansion_new_next_witness
    {p : Predicate Clock Var} {F G : TransitionForm Clock Var}
    (hexp : catalogue.PExpansion p F G)
    {M : StateForm Clock Var} (hM : G.nextPart = some M)
    (l : Local Clock Var) (hl : l ∈ M.locals)
    (hnew : ¬ ∃ N, F.nextPart = some N ∧ l ∈ N.locals) :
    ∃ B N, catalogue.Branch p G.current.resets B ∧
      SyntacticallySubsumed B G ∧ B.nextPart = some N ∧ l ∈ N.locals := by
  classical
  rcases hexp with ⟨_, rfl⟩ | ⟨hopen, hext, hclosed, hminimal⟩
  · exact (hnew ⟨M, hM, hl⟩).elim
  rcases hclosed with hnone | ⟨B, hB, hBG⟩
  · exact (hnone (branch_exists_of_not_ruleClosed hopen G.current.resets)).elim
  let Q : Local Clock Var → Prop := fun x =>
    (∃ N, F.nextPart = some N ∧ x ∈ N.locals) ∨
      (∃ N, B.nextPart = some N ∧ x ∈ N.locals)
  let H := G.restrictLocals (fun _ => True) Q
  have hFH : SyntacticallySubsumed F H :=
    hext.restrictLocalsTarget (fun _ => True) Q (by intros; trivial)
      (fun N _ hn _ x hx => Or.inl ⟨N, hn, hx⟩)
  have hBH : SyntacticallySubsumed B H :=
    hBG.restrictLocalsTarget (fun _ => True) Q (by intros; trivial)
      (fun N _ hn _ x hx => Or.inr ⟨N, hn, hx⟩)
  have hGH := hminimal H hFH (Or.inr ⟨B, hB, hBH⟩)
    (G.restrictLocals_subsumed (fun _ => True) Q)
  obtain ⟨M', hM', hi, _⟩ := hGH.next M hM
  have he : M' = M.restrictLocals Q := by
    simpa only [H, TransitionForm.restrictLocals, hM, Option.map_some,
      Option.some.injEq] using hM'.symm
  subst M'
  have hx : Q l := (hi.locals hl).2
  obtain ⟨N, hn, hln⟩ := hx.resolve_left hnew
  exact ⟨B, N, hB, hBG, hn, hln⟩

end STLTableau.Section3.ConcreteContextual
