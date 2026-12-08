import STLTableaux.Automata.Recognition.NormalizedInputLabelSemantics
import STLTableauxArchive.Automata.Translation.NormalizedInputReachability
import STLTableauxArchive.Automata.Translation.InitialTerminalSupport
import STLTableauxArchive.Automata.Recognition.LegacyNormalizedInputLabelSemantics

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var State : Type*}

theorem inputTableau_execution_flow_normalizedReady [DecidableEq Clock] [Infinite Clock]
    (X : Set Var) (root : Formula.NormalizedInput Var)
    (h : (inputTableau (Clock := Clock) X root).TranslationReady)
    (τ : ℝ) (hτ : 0 < τ)
    {σ : FiniteSignal (inputTableau (Clock := Clock) X root).HAVar}
    (e : ((inputTableau X root).toAutomaton h τ hτ).Execution σ) (i : Fin e.count) :
    (e.start i).val.1.val.NormalizedReady := by
  obtain ⟨l, hl, _⟩ := e.initial_mem
  exact inputTableau_modeSteps_normalizedReady X root
    (Tableau.execution_start_modeSteps _ h τ hτ e i)
    (inputTableau_initial_normalizedReady X root hl)

/-- For a real execution of a checked normalized-input tableau, syntax, atom satisfaction
and nonterminality of each positive-flow mode are derived. On a corresponding
partition piece, its whole label holds exactly when its markers agree.
This does not assert existence of that piece/marker assignment for all jumps. -/
theorem inputTableau_flow_labels_iff_markers [DecidableEq Clock] [Infinite Clock]
    (X : Set Var) (root : Formula.NormalizedInput Var)
    (h : (inputTableau (Clock := Clock) X root).TranslationReady)
    {σ : FiniteSignal (inputTableau (Clock := Clock) X root).HAVar}
    (e : ((inputTableau X root).toAutomaton h σ.horizon σ.horizon_pos).Execution σ)
    {ρ : FiniteSignal Var} (hp : (inputTableau X root).ProjectsTo σ ρ)
    (m : Fin (e.count + 1) → Marker)
    (hfirst : m ⟨0, by omega⟩ = ●) (hlast : m ⟨e.count, by omega⟩ = ●)
    (i : Fin e.count) (P : IntervalPartition ρ.domain)
    (k : STLTableau.Judgement.Position P) (hk : k.val < P.size)
    (he : P.interval ⟨k.val, hk⟩ = (e.markedFlowPartition m hfirst hlast).interval i)
    (α : ClockValuation Clock) :
    (∀ l ∈ (inputTableau X root).label (e.start i).val.1.val, l.holds ρ P α k) ↔
      ∀ b, Local.marker b ∈ (inputTableau X root).label (e.start i).val.1.val →
        m ⟨i.val, by omega⟩ = b := by
  have hs := inputTableau_execution_flow_normalizedReady X root h _ _ e i
  have hn := Tableau.execution_flow_nonterminal (inputTableau X root) h _ _ e rfl
    (finiteRootTableau_execution_initial_nonterminal X root.val h _ _ e) i
  exact (markedFlow_labels_hold_iff (inputTableau X root) h _ _ e hp m hfirst hlast
    i P k hk he (fun l hl => hs.1 l hl.1) α).trans (and_iff_right hn)

end STLTableau.Section4.Finiteness
