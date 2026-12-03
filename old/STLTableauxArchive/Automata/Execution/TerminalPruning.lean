import STLTableaux.Automata.Execution.TerminalPruning
import STLTableauxArchive.Automata.Translation.TableauAutomata

namespace STLTableau.Section4.Tableau
open STLTableau.Section3
variable {Clock Var State : Type*}

/-- Explicit translation entry point for the language-preserving restriction. -/
def toPrunedAutomaton (T : Tableau Clock Var State) (h : T.TranslationReady)
    (τ : ℝ) (hτ : 0 < τ) :=
  T.pruneTerminal.toAutomaton (T.pruneTerminal_translationReady h) τ hτ

end STLTableau.Section4.Tableau
