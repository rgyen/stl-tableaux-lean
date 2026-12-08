import STLTableaux.Automata.Recognition.NormalizedInputLabelSemantics
import STLTableauxArchive.Automata.Recognition.ExecutionFlowPartition

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var State : Type*}

/-- Once a full-domain partition piece agrees with a marked positive-flow
piece, numerical atoms are discharged by the actual execution. Only terminal
exclusion and marker agreement remain. No suffix invariant is assumed. -/
theorem markedFlow_labels_hold_iff (T : Tableau Clock Var State)
    (h : T.TranslationReady) (τ : ℝ) (hτ : 0 < τ)
    {σ : FiniteSignal T.HAVar} (e : (T.toAutomaton h τ hτ).Execution σ)
    {ρ : FiniteSignal Var} (hp : T.ProjectsTo σ ρ)
    (m : Fin (e.count + 1) → Marker)
    (hfirst : m ⟨0, by omega⟩ = ●) (hlast : m ⟨e.count, by omega⟩ = ●)
    (i : Fin e.count) (P : IntervalPartition ρ.domain)
    (k : STLTableau.Judgement.Position P) (hk : k.val < P.size)
    (he : P.interval ⟨k.val, hk⟩ = (e.markedFlowPartition m hfirst hlast).interval i)
    (hs : ∀ l ∈ T.label (e.start i).val.1.val, l.NormalizedReady)
    (α : ClockValuation Clock) :
    (∀ l ∈ T.label (e.start i).val.1.val, l.holds ρ P α k) ↔
      Local.terminal ∉ T.label (e.start i).val.1.val ∧
      (∀ b, Local.marker b ∈ T.label (e.start i).val.1.val → m ⟨i.val, by omega⟩ = b) := by
  rw [normalizedReady_labels_hold_iff T _ hs ρ P α k hk]
  have hatom : ∀ a, Local.predicate (.plain (.atom a)) ∈ T.label (e.start i).val.1.val →
      ∀ u : ρ.Time, u.val ∈ (P.interval ⟨k.val, hk⟩).carrier → a.Holds (ρ.value u) := by
    intro a ha u hu
    let t : σ.Time := ⟨u.val, u.property.1, hp.1.symm ▸ u.property.2⟩
    exact T.markedFlowPartition_projected_atom h τ hτ e hp m hfirst hlast i t u rfl
      (he ▸ hu) a ha
  rw [and_iff_left hatom, he, e.markedFlowPartition_leftMarker m hfirst hlast i]

end STLTableau.Section4.Finiteness
