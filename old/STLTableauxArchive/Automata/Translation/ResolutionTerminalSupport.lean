import STLTableaux.Automata.Translation.InitialTerminalSupport

namespace STLTableau.Section4.Finiteness
open STLTableau.Section3
variable {Clock Var : Type*}

theorem Resolve.noCurrentTerminal [DecidableEq Clock]
    {J H A : MixedJ Clock Var} (hd : Resolve J H A)
    (hj : NoCurrentTerminal J) : NoCurrentTerminal H := by
  induction hd with
  | leaf => exact hj
  | conj _ _ ih ig => exact ⟨ih hj.1, ig hj.2⟩
  | reset _ _ ih => exact ih hj
  | structural he _ ih => exact ih (he.noCurrentTerminal_iff.mp hj)
  | expandCtx hb _ _ _ ih => exact ⟨trivial, ih ⟨hb.noCurrentTerminal, hj.2⟩⟩
  | expandSolo hb _ _ _ ih => exact ⟨trivial, ih hb.noCurrentTerminal⟩
  | boundaryRequired _ _ _ ih =>
    apply ih
    simpa only [NoCurrentTerminal, noCurrentTerminal_withBoundaryGuard, true_and] using hj.2
  | boundaryOptional _ _ _ ih =>
    apply ih
    simpa only [NoCurrentTerminal, noCurrentTerminal_withBoundaryGuard, true_and] using hj.2
  | unusedReset _ _ _ _ _ ih => exact ih hj

end STLTableau.Section4.Finiteness
