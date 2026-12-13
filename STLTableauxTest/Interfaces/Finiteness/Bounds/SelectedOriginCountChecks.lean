import STLTableaux.Finiteness.Bounds.SelectedOriginCount
open STLTableau.Section4.Finiteness
#check InputOrigins.connectedFamily_card_le_one
#check InputOrigins.endedFamily_endpoint_window
#check InputOrigins.endedFamily_card_bound
#check InputOrigins.boundedFamily_card_bound
#check InputOrigins.boundedFamily_card_le_resolution
#check TruthPartitionIntervals.unbounded_truthBlock_unique
#check InputOrigins.unboundedFamily_card_le_one

open STLTableau in
example {Clock Var : Type*} [DecidableEq Clock] {σ : FiniteSignal Var}
    {P : IntervalPartition σ.domain} {α : ClockValuation Clock}
    {k : STLTableau.Judgement.Position P} {N : Section3.StateForm Clock Var}
    (O : InputOrigins σ P α k N) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) :
    (boundedFamily N kind I φ).card ≤ intervalResolution I :=
  O.boundedFamily_card_le_resolution kind I φ

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``InputOrigins.connectedFamily_card_le_one,
    ``InputOrigins.endedFamily_endpoint_window,
    ``InputOrigins.endedFamily_card_bound, ``InputOrigins.boundedFamily_card_bound,
    ``InputOrigins.boundedFamily_card_le_resolution,
    ``TruthPartitionIntervals.unbounded_truthBlock_unique,
    ``InputOrigins.unboundedFamily_card_le_one] do
    let axs ← Lean.collectAxioms name
    Lean.logInfo m!"{name}: {axs}"
    for axiomName in axs do
      unless allowed.contains axiomName do
        throwError "{name} depends on unapproved axiom: {axiomName}"
