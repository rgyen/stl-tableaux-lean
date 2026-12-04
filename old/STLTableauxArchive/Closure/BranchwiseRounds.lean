import STLTableauxArchive.Closure.ContextualBranchRebase
import STLTableauxArchive.Closure.Expansion.BranchwiseClosure
import STLTableauxArchive.Closure.FixedExpansionOrder
import STLTableauxArchive.Closure.AlphaBranchwiseExpansion

namespace STLTableau.Section3
variable {Clock Var : Type*}

namespace ExpansionFamily.CurrentExpansionPath
variable {Step Step' : Predicate Clock Var → TransitionForm Clock Var →
    TransitionForm Clock Var → Prop}

theorem mono {F G : TransitionForm Clock Var} (h : CurrentExpansionPath Step F G)
    (hs : ∀ {p F G}, Local.predicate p ∈ F.current.locals → Step p F G → Step' p F G) :
    CurrentExpansionPath Step' F G := by
  induction h with
  | nil F => exact .nil F
  | cons hp hstep ht ih => exact .cons hp (hs hp hstep) ih

theorem mem_some_level {F G : TransitionForm Clock Var} (h : CurrentExpansionPath Step F G) :
    ∃ i, G ∈ BranchwiseExpansion.level Step
      (fun A => {p | Local.predicate p ∈ A.current.locals}) F i := by
  let current := fun A : TransitionForm Clock Var => {p | Local.predicate p ∈ A.current.locals}
  have aux : ∀ {A B : TransitionForm Clock Var}, CurrentExpansionPath Step A B →
      ∀ i, A ∈ BranchwiseExpansion.level Step current F i →
      ∃ j, B ∈ BranchwiseExpansion.level Step current F j := by
    intro A B hAB
    induction hAB with
    | nil => exact fun i hi => ⟨i, hi⟩
    | cons hp hs ht ih =>
        intro i hi
        exact ih (i + 1) ⟨_, hi, _, hp, hs⟩
  exact aux h 0 rfl

end ExpansionFamily.CurrentExpansionPath

namespace ConcreteContextual

/-- Global minimality among all rule-closed targets implies minimality for
one of their witnessing branches. This implication need not be reversible. -/
theorem branchwise_of_pExpansion [DecidableEq Clock]
    {p : Predicate Clock Var} {F G : TransitionForm Clock Var}
    (hp : Local.predicate p ∈ F.current.locals) (h : catalogue.PExpansion p F G) :
    catalogue.BranchwisePExpansion p F G := by
  rcases h with hi | ⟨hopen, hFG, hclosed, hmin⟩
  · exact Or.inl hi
  · rcases hclosed with hnone | ⟨B, hB, hBG⟩
    · exact (hnone (branch_exists_of_not_ruleClosed hopen G.current.resets)).elim
    obtain ⟨A, hA, hAG⟩ := branch_under_source_subsumed hp hFG hB hBG
    exact Or.inr ⟨A, hA, hFG, hAG,
      fun H hFH hAH hHG => hmin H hFH (Or.inr (branch_rebase hA hAH)) hHG⟩

theorem alphaBranchwise_of_alphaPExpansion [DecidableEq Clock]
    {p : Predicate Clock Var} {F G : TransitionForm Clock Var}
    (hp : Local.predicate p ∈ F.current.locals) (h : AlphaPExpansion p F G) :
    AlphaBranchwisePExpansion p F G := by
  obtain ⟨Fa, ha, hstep⟩ := h
  exact ⟨Fa, ha, branchwise_of_pExpansion (by rwa [ha.current]) hstep⟩

/-- Proposition 4.16: keep the satisfied branch fixed when minimizing below
the normalized union, preserving truth and both scoped invariants. -/
theorem satisfied_alphaBranchwise_preserving [DecidableEq Clock] [Infinite Clock]
    (F : TransitionForm Clock Var) (p : Predicate Clock Var)
    (hp : Local.predicate p ∈ F.current.locals)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hs : F.holds σ P α k) (hi : F.EvaluatedInvariant σ P α k)
    (hst : F.UnderlyingStable σ P) :
    ∃ G, AlphaBranchwisePExpansion p F G ∧ G.holds σ P α k ∧
      G.EvaluatedInvariant σ P α k ∧ G.UnderlyingStable σ P := by
  classical
  by_cases hc : catalogue.RuleClosedFor F p
  · exact ⟨F, ⟨F, .refl F, Or.inl ⟨hc, rfl⟩⟩, hs, hi, hst⟩
  · obtain ⟨e, B, U, hf, hFU, hb, hBU, hSat, hInv, hStable⟩ :=
      preserving_union_for F p hp hc σ P α k hs hi hst
    obtain ⟨G, hstep, hGU⟩ := catalogue.branchwisePExpansion_exists_below hb hFU hBU
    exact ⟨G, ⟨F.alphaNext e, .step F e hf (.refl _), hstep⟩,
      hGU.sound σ P α k hSat, hGU.evaluatedInvariant σ P α k hInv,
      hGU.underlyingStable σ P hStable⟩

end ConcreteContextual

namespace ExpansionFamily

theorem Sequence.currentExpansionPath
    {Step : Predicate Clock Var → TransitionForm Clock Var → TransitionForm Clock Var → Prop}
    (mono : ∀ {p F G}, Step p F G → F.current.locals ⊆ G.current.locals)
    {ps F G} (h : Sequence Step ps F G)
    (hp : ∀ p ∈ ps, Local.predicate p ∈ F.current.locals) :
    CurrentExpansionPath Step F G := by
  induction h with
  | nil F => exact .nil F
  | cons hs ht ih =>
      exact .cons (hp _ List.mem_cons_self) hs
        (ih (fun p hm => mono hs (hp p (List.mem_cons_of_mem _ hm))))

theorem level_currentExpansionPath
    {Step : Predicate Clock Var → TransitionForm Clock Var → TransitionForm Clock Var → Prop}
    (mono : ∀ {p F G}, Step p F G → F.current.locals ⊆ G.current.locals)
    {F G : TransitionForm Clock Var} (i : ℕ) (h : G ∈ level Step F i) :
    CurrentExpansionPath Step F G := by
  induction i generalizing G with
  | zero =>
      have hGF : G = F := h
      subst G
      exact .nil F
  | succ i ih =>
      obtain ⟨H, hH, ps, hen, hseq⟩ := h
      exact (ih hH).append (hseq.currentExpansionPath mono (fun p hp => (hen.2 p).1 hp))

end ExpansionFamily

namespace ConcreteContextual
open ExpansionFamily

section
variable [DecidableEq Clock]

theorem branchwiseExpansionLevel_subset_alpha (F : TransitionForm Clock Var) (n : ℕ) :
    branchwiseExpansionLevel F n ⊆ alphaBranchwiseExpansionLevel F n := by
  induction n with
  | zero => exact Set.Subset.refl _
  | succ n ih =>
    rintro G ⟨H, hH, p, hp, hs⟩
    exact ⟨H, ih hH, p, hp, H, .refl _, hs⟩

end

/-- Every minimal closure has a finite branchwise derivation, using the
literal representatives of the given closure. -/
theorem minimal_closure_branchwise_path [DecidableEq Clock]
    {F U : TransitionForm Clock Var} (hc : catalogue.IsClosure F U) :
    CurrentExpansionPath catalogue.BranchwisePExpansion F U := by
  obtain ⟨i, hm⟩ := minimal_closure_mem_expansion_level hc
  exact (level_currentExpansionPath literalStepLaws.current_mono i hm).mono
    (fun hp hs => branchwise_of_pExpansion hp hs)

theorem minimal_closure_mem_branchwise_level [DecidableEq Clock]
    {F U : TransitionForm Clock Var} (hc : catalogue.IsClosure F U) :
    ∃ i, U ∈ branchwiseExpansionLevel F i :=
  (minimal_closure_branchwise_path hc).mem_some_level

/-- The appendix's fixed-order search works inside the larger branchwise
family. Its auxiliary round count is independent of one-step level depth. -/
theorem minimal_closure_mem_fixed_branchwise_rounds [DecidableEq Clock]
    (order : TransitionForm Clock Var → List (Predicate Clock Var))
    (enumerates : ∀ F, EnumeratesCurrent (order F) F)
    {F U : TransitionForm Clock Var} (hc : catalogue.IsClosure F U) :
    ∃ i, U ∈ fixedLevel catalogue.BranchwisePExpansion order F i := by
  obtain ⟨i, hz⟩ := literal_level_rank_eventually_zero F
  have hm := minimal_closure_mem_fixed_expansion_level_at_rank_zero order enumerates hc i
    (hz i le_rfl)
  refine ⟨i, ?_⟩
  have aux : ∀ n, catalogue.fixedExpansionLevel order F n ⊆
      fixedLevel catalogue.BranchwisePExpansion order F n := by
    intro n
    induction n with
    | zero => exact Set.Subset.refl _
    | succ n ih =>
        rintro G ⟨H, hH, hseq⟩
        have convert : ∀ {ps : List (Predicate Clock Var)} {A B : TransitionForm Clock Var},
            catalogue.ExpansionSequence ps A B →
            (∀ p ∈ ps, Local.predicate p ∈ A.current.locals) →
            Sequence catalogue.BranchwisePExpansion ps A B := by
          intro ps A B seq
          induction seq with
          | nil A => exact fun _ => .nil A
          | cons hs ht ihseq =>
              intro hp
              exact .cons (branchwise_of_pExpansion (hp _ List.mem_cons_self) hs)
                (ihseq (fun p hmem => hs.extension.current.locals
                  (hp p (List.mem_cons_of_mem _ hmem))))
        exact ⟨H, ih hH, convert hseq (fun p hp => ((enumerates H).2 p).1 hp)⟩
  exact aux i hm

/-- A satisfied minimal closure below a satisfied, closed branchwise
extension. The chosen source representative and both paths are explicit. -/
theorem satisfied_closure_branchwise_path [DecidableEq Clock] [Infinite Clock]
    (F : TransitionForm Clock Var) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hs : F.holds σ P α k) (hi : F.EvaluatedInvariant σ P α k)
    (hst : F.UnderlyingStable σ P) :
    ∃ G Fa U, CurrentExpansionPath AlphaBranchwisePExpansion F G ∧
      catalogue.IsClosed G ∧ G.holds σ P α k ∧ G.EvaluatedInvariant σ P α k ∧
      NextAlphaPath F Fa ∧ catalogue.IsClosure Fa U ∧
      CurrentExpansionPath catalogue.BranchwisePExpansion Fa U ∧
      SyntacticallySubsumed U G ∧ U.holds σ P α k ∧
      U.EvaluatedInvariant σ P α k ∧ U.UnderlyingStable σ P := by
  obtain ⟨i, hz⟩ := alpha_level_rank_eventually_zero F
  obtain ⟨G, hm, hsat, hinv, hstable⟩ := alpha_level_satisfied F σ P α k hs hi hst i
  have hclosed := (familyRank_zero_iff_closed (alpha_expansionLevel_bounded F i)).1
    (hz i le_rfl) G hm
  obtain ⟨Fa, hp, hFaG⟩ := alpha_level_source F i hm
  obtain ⟨U, hc, hUG⟩ := catalogue.exists_minimal_closed_extension_below hFaG hclosed
  have hG := (level_currentExpansionPath alphaStepLaws.current_mono i hm).mono
    (Step' := AlphaBranchwisePExpansion (Clock := Clock) (Var := Var))
    (fun hp hs => alphaBranchwise_of_alphaPExpansion hp hs)
  exact ⟨G, Fa, U, hG, hclosed, hsat, hinv, hp, hc, minimal_closure_branchwise_path hc,
    hUG, hUG.sound σ P α k hsat, hUG.evaluatedInvariant σ P α k hinv,
    hUG.underlyingStable σ P hstable⟩

end ConcreteContextual

run_elab do
  for name in #[``ConcreteContextual.branchwise_of_pExpansion,
      ``ConcreteContextual.satisfied_alphaBranchwise_preserving,
      ``ConcreteContextual.minimal_closure_mem_branchwise_level,
      ``ConcreteContextual.minimal_closure_mem_fixed_branchwise_rounds,
      ``ConcreteContextual.satisfied_closure_branchwise_path] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"

end STLTableau.Section3
