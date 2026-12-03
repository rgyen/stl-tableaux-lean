/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.Derivation.ResolveSubformula
import STLTableaux.Finiteness.Inventory.Subgraph

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*} [DecidableEq Clock]

theorem Derives.next_formula_below {N M : Section3.StateForm Clock Var} {F : Section3.TransitionForm Clock Var}
    (D : Derives N F) (φ : Formula Var) (hN : Finiteness.StateFormulasBelow φ N)
    (hn : F.nextPart = some M) (p : Predicate Clock Var) (hp : Local.predicate p ∈ M.locals) : p.formula ≼ φ :=
  (D.formulas_below φ hN).2 M hn (.predicate p) hp

/-- Every actual run from a confined root has confined FULL current and next
labels at every state, independently of recognition or satisfaction. -/
theorem Derives.run_formulas_below
    (X : Set Var) (Q : Set Clock) (root : Section3.StateForm Clock Var) (φ : Formula Var)
    (hroot : Finiteness.StateFormulasBelow φ root)
    (p : Path Clock (Section3.TransitionForm Clock Var))
    (hr : p.run (JudgementTableau.tableau X Q root Derives)) :
    Subgraph.AllStates {F | Finiteness.FormFormulasBelow φ F} p := by
  have go : ∀ q : Path Clock (Section3.TransitionForm Clock Var),
      q.valid (JudgementTableau.tableau X Q root Derives) →
      Finiteness.FormFormulasBelow φ q.firstState →
      Subgraph.AllStates {F | Finiteness.FormFormulasBelow φ F} q := by
    intro q
    induction q with
    | last e F => intro hv hf; exact hf
    | step e F tail ih =>
      intro hv hf
      obtain ⟨N,hn,hD,hIncoming⟩ := hv.2.2.2.2
      exact ⟨hf,ih hv.2.1 (hD.formulas_below φ (hf.2 N hn))⟩
  exact go p hr.1 (hr.2.1.formulas_below φ hroot)
end STLTableau.Section4.Finiteness
