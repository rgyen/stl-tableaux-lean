/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Syntax.TransitionForms

/-! Literal no-capture obstructions. These are structural counterexamples to
unconditional common-extension existence, not semantic counterexamples to
tableau completeness or a proof that a particular rule branch is forced. -/
namespace STLTableau.Section3

variable {Clock Var : Type*}

/-- A free next occurrence in one operand and a next reset of the same clock
in the other operand prohibit every syntactic common extension. An infinite
supply of *new* clocks cannot remove this conflict in existing names. -/
theorem next_capture_no_common_extension
    {F B : TransitionForm Clock Var} {N M : StateForm Clock Var}
    (hN : F.nextPart = some N) (hM : B.nextPart = some M)
    {c : Clock} {a : NNReal}
    (hfree : c ∈ N.localClocks \ N.resets.clocks)
    (hreset : M.resets.value c = some a) :
    ¬ ∃ U, SyntacticallySubsumed F U ∧ SyntacticallySubsumed B U := by
  rintro ⟨U, hFU, hBU⟩
  obtain ⟨V, hV, _, hno⟩ := hFU.next N hN
  obtain ⟨W, hW, hMW, _⟩ := hBU.next M hM
  have he : V = W := Option.some.inj (hV.symm.trans hW)
  subst W
  exact Set.disjoint_left.1 hno ⟨a, hMW.resets c a hreset⟩ hfree

/-- The corresponding failure for two inconsistent next resets. -/
theorem next_reset_conflict_no_common_extension
    {F B : TransitionForm Clock Var} {N M : StateForm Clock Var}
    (hN : F.nextPart = some N) (hM : B.nextPart = some M)
    {c : Clock} {a b : NNReal}
    (hresetN : N.resets.value c = some a)
    (hresetM : M.resets.value c = some b) (hne : a ≠ b) :
    ¬ ∃ U, SyntacticallySubsumed F U ∧ SyntacticallySubsumed B U := by
  rintro ⟨U, hFU, hBU⟩
  obtain ⟨V, hV, hNV, _⟩ := hFU.next N hN
  obtain ⟨W, hW, hMW, _⟩ := hBU.next M hM
  have he : V = W := Option.some.inj (hV.symm.trans hW)
  subst W
  exact hne (Option.some.inj
    ((hNV.resets c a hresetN).symm.trans (hMW.resets c b hresetM)))

end STLTableau.Section3
