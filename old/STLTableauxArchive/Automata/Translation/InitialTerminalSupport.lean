import STLTableauxArchive.Finiteness.Derivation.DerivationRelation
import STLTableauxArchive.Automata.Translation.ResolutionTerminalSupport
import STLTableaux.Automata.Translation.InitialTerminalSupport
import STLTableauxArchive.Automata.Translation.RootAutomata
import STLTableauxArchive.Automata.Recognition.TableauExecutionTime

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

theorem alpha_current_terminal_iff {F G : Section3.TransitionForm Clock Var}
    (ha : Section3.TransitionForm.AlphaEquivalent F G) :
    Local.terminal ∈ F.current.locals ↔ Local.terminal ∈ G.current.locals := by
  induction ha with
  | refl => rfl
  | outer F e _ =>
    change Local.terminal ∈ Local.rename e '' F.current.locals ↔ _
    constructor
    · rintro ⟨l, hl, he⟩
      cases l with
      | terminal => exact hl
      | marker => cases he
      | predicate => cases he
    · intro hl
      exact ⟨.terminal, hl, rfl⟩
  | next => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ig => exact ih.trans ig


theorem contextual_branch_no_terminal [DecidableEq Clock]
    {p : Predicate Clock Var} {Λ : ClockResetSet Clock}
    {B : Section3.TransitionForm Clock Var}
    (hb : ConcreteContextual.catalogue.Branch p Λ B) : Local.terminal ∉ B.current.locals := by
  obtain ⟨R, A, hr, ha, rfl⟩ := hb
  exact fun ht => mixed_branch_no_terminal hr ((alpha_current_terminal_iff ha).mp ht)

theorem closure_no_terminal [DecidableEq Clock]
    {Φ U : Section3.TransitionForm Clock Var}
    (hc : ConcreteContextual.catalogue.IsClosure Φ U)
    (hΦ : Local.terminal ∉ Φ.current.locals) : Local.terminal ∉ U.current.locals := by
  let V : Section3.TransitionForm Clock Var :=
    { U with current := { U.current with
      locals := {l ∈ U.current.locals | l ≠ Local.terminal}
      locals_finite := U.current.locals_finite.subset (fun _ hl => hl.1) } }
  have hΦV : Section3.SyntacticallySubsumed Φ V := by
    refine ⟨⟨hc.extension.current.guards, hc.extension.current.resets, ?_⟩,
      hc.extension.outerFresh, hc.extension.next⟩
    intro l hl
    exact ⟨hc.extension.current.locals hl, fun he => hΦ (he ▸ hl)⟩
  have hVU : Section3.SyntacticallySubsumed V U := by
    have hr := Section3.SyntacticallySubsumed.refl U
    exact ⟨⟨hr.current.guards, hr.current.resets, fun _ hl => hl.1⟩,
      Set.disjoint_left.mpr (fun _ hc hd => hd.2 hc), hr.next⟩
  have hclosed : ConcreteContextual.catalogue.IsClosed V := by
    intro p hp
    rcases hc.closed p hp.1 with hn | ⟨B, hb, hs⟩
    · exact Or.inl hn
    · refine Or.inr ⟨B, hb, ⟨⟨hs.current.guards, hs.current.resets, ?_⟩,
        hs.outerFresh, hs.next⟩⟩
      intro l hl
      exact ⟨hs.current.locals hl, fun he => contextual_branch_no_terminal hb (he ▸ hl)⟩
  intro ht
  exact ((hc.minimal V hΦV hclosed hVU).current.locals ht).2 rfl

theorem derives_no_terminal [DecidableEq Clock]
    {N : Section3.StateForm Clock Var} {F : Section3.TransitionForm Clock Var}
    (hd : Derives N F) (hn : Local.terminal ∉ N.locals) : Local.terminal ∉ F.current.locals := by
  cases hd with
  | original hc _ => exact closure_no_terminal hc hn
  | resolved hd hi hf _ =>
    exact (normalize_noCurrentTerminal _ hf.normalizes).mpr
      (hd.noCurrentTerminal ((normalize_noCurrentTerminal _ hi.normalizes).mp hn))

theorem finiteRootTableau_initial_nonterminal [DecidableEq Clock] [Infinite Clock]
    (X : Set Var) (root : Formula Var)
    (e : EdgeLabel Clock × Section3.TransitionForm Clock Var)
    (he : e ∈ (finiteRootTableau (Clock := Clock) X root).initial) :
    Local.terminal ∉ (finiteRootTableau (Clock := Clock) X root).label e.2 := by
  have hn := derives_no_terminal he.1.1
    (by simp [Section3.StateForm.ofLocal])
  exact fun ht => hn ht.1

theorem finiteRootTableau_execution_initial_nonterminal
    [DecidableEq Clock] [Infinite Clock] (X : Set Var) (root : Formula Var)
    (h : (finiteRootTableau (Clock := Clock) X root).TranslationReady)
    (τ : ℝ) (hτ : 0 < τ)
    {σ : FiniteSignal (finiteRootTableau (Clock := Clock) X root).HAVar}
    (e : ((finiteRootTableau (Clock := Clock) X root).toAutomaton h τ hτ).Execution σ) :
    e.initialState.val.1 ∉ (finiteRootTableau (Clock := Clock) X root).terminalModes := by
  obtain ⟨l, hl, _⟩ := e.initial_mem
  exact finiteRootTableau_initial_nonterminal X root (l, e.initialState.val.1.val) hl

/-- The concrete generated tableau discharges the initial-mode premise;
terminal acceptance cannot occur at an early stopping time. -/
theorem finiteRootTableau_terminal_acceptance_exhausts
    [DecidableEq Clock] [Infinite Clock] (X : Set Var) (root : Formula Var)
    (h : (finiteRootTableau (Clock := Clock) X root).TranslationReady)
    {σ : FiniteSignal (finiteRootTableau (Clock := Clock) X root).HAVar}
    (e : ((finiteRootTableau (Clock := Clock) X root).toAutomaton
      h σ.horizon σ.horizon_pos).Execution σ)
    (ht : e.finalState.val.1 ∈ (finiteRootTableau (Clock := Clock) X root).terminalModes) :
    e.boundary ⟨e.count, by omega⟩ = σ.horizon :=
  Tableau.execution_terminal_acceptance_exhausts _ h _ _ e rfl
    (finiteRootTableau_execution_initial_nonterminal X root h _ _ e) ht

end STLTableau.Section4.Finiteness
