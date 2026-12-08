/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Syntax.FaithfulNormalizedSyntax

/-! Raw minimal closures preserve admitted syntax and distinct endpoint clocks.
The proof uses literal restriction/minimality, without alpha conversion. -/
namespace STLTableau.Section3.ConcreteMixed
variable {Clock Var : Type*}
theorem closure_ready [DecidableEq Clock]
    {anchor F : TransitionForm Clock Var}
    (hc : catalogue.IsClosure anchor F) (hready : anchor.Ready) : F.Ready := by
  have ha : SyntacticallySubsumed anchor (F.restrictLocals Local.Ready Local.Ready) :=
    hc.extension.restrictLocalsTarget _ _ hready.1 (fun N M hn hm => hready.2 N hn)
  have hf : catalogue.IsClosed (F.restrictLocals Local.Ready Local.Ready) := by
    intro p hp
    have hpF : Local.predicate p ∈ F.current.locals := hp.1
    have hpr : p.Ready := hp.2
    rcases hc.closed p hpF with hnone | ⟨B,hB,hBF⟩
    · exact Or.inl hnone
    · have hreadyB := branch_ready hB hpr
      exact Or.inr ⟨B,hB,hBF.restrictLocalsTarget _ _ hreadyB.1
        (fun N M hn hm => hreadyB.2 N hn)⟩
  have he := catalogue.minimal_restriction_eq hc Local.Ready Local.Ready ha hf
  rw [he]
  exact F.restrict_ready
end STLTableau.Section3.ConcreteMixed
