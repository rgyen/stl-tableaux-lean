/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Automata.Translation.HatAutomaton

namespace STLTableau.Section4.Tableau
variable {Clock Var State : Type*} (T : Tableau Clock Var State)

theorem hat_shared_name (x : T.realVariables) :
    T.hatMonitorName (.inl (.inl x)) = T.hatSystemName x.val := rfl

theorem hat_dwell_private (x : Var) : T.hatMonitorName T.hatDwell ≠ T.hatSystemName x :=
  by intro eq; cases eq

end STLTableau.Section4.Tableau
