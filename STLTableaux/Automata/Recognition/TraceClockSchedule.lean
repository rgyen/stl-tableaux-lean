import STLTableaux.Tableau.Construction.Tableau

/-! Frames of a trace indexed by their position. -/
namespace STLTableau.Section4.Trace
open Section3
variable {Clock Var : Type*}

def frameAt : (t : Trace Clock Var) → Fin t.length → Section3.StateForm Clock Var
  | .last S, _ => S
  | .step S t, i => Fin.cases S t.frameAt i

end STLTableau.Section4.Trace
