/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.ClockAllocation.SharedRoleAllocation
import STLTableaux.Finiteness.Inventory.SharedRoleInventory
import STLTableaux.Finiteness.ClockAllocation.AllocatedSelectedPath

/-! Extend a physical assignment without changing any name on the
incoming support. The same selected tree supplies the successor frame. -/
namespace STLTableau.Section4.SharedSpare
open Finiteness Section3
open scoped STL
local notation "StateForm" => Section3.StateForm
local notation "TransitionForm" => Section3.TransitionForm
noncomputable section
variable {Clock Var : Type*} {root : Formula Var}
variable [Infinite Clock] {N : StateForm Clock Var} {inc : Equiv.Perm Clock}
/-- In the induction, v is a ghost realization of the private role tags.
Only inc appears on the path. -/
def Packed (root : Formula Var) (N : StateForm Clock Var) (inc : Equiv.Perm Clock) : Prop :=
  ∃ (v : Equiv.Perm Clock) (f : SlotFrame (virtual root) N v), Realizes f.role inc

section Extension
variable [DecidableEq Clock] {J H Er : MixedJ Clock Var} {W : Set Clock}
    {owned : OwnedPending J N.resets W}
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}

theorem extend
    (O : InputOrigins σ P α k N)
    (T : SelectedTree O.eligible O.strictClocks owned H Er)
    (root : Formula Var) (hN : StateFormulasBelow root N)
    (hInput : SafeNormalization J (.ofState N)) (hLocal : ∀ l, l ∈ owned.locals ↔ l ∈ N.locals)
    (hEmpty : owned.nextInputs = [])
    {A : Set Clock} {F : TransitionForm Clock Var}
    (hFacts : SelectedOutputFacts owned A O.strictClocks σ P α k H Er F)
    (packed : Packed root N inc) :
    ∃ (_C : ResolvedCertificate N F) (e : Equiv.Perm Clock),
      (∀ c ∈ (TransitionForm.ofState N).allClocks, e c = inc c) ∧
      F.holds σ P α k ∧
      FiniteInventory.TransitionWithin
        (FiniteInventory.locals (rootPlainFormulas root) (table root))
        (FiniteInventory.guards (table root)) (FiniteInventory.resets (table root))
        (renameTransition e F) ∧
      ∀ M, F.nextPart = some M → Packed root M e := by
  classical
  obtain ⟨v,f,hf⟩ := packed
  have hBelow := T.ledger_sources_below root hN hInput hFacts.1 hFacts.2.1
  have cap : ∀ u ∈ rootTemporalSignatures root, temporalOriginCap u.2.1 + 1 ≤
      (SlotFrame.familySlots (virtual (Clock := Clock) root) u.1 u.2.1 u.2.2).card :=
    fun u hu => (rootSlot_family_card root u.1 u.2.1 u.2.2 hu).symm.le
  obtain ⟨newSlot,hnew,hprops⟩ := f.exists_opening_slots root cap
  have hFamily := fun sig => (hprops sig).1
  have hfree := fun sig => (hprops sig).2
  obtain ⟨e,he,hagree⟩ := physical hBelow hInput hLocal hFamily hnew hfree hf
  let C : ResolvedCertificate N F := ⟨J,H,Er,T.realize,hInput,hFacts.1,hFacts.2.1⟩
  have hFormulas := T.realize.normalized_formulas_below hInput hFacts.1 root hN
  have ht := T.retrospective_transition_typed O root hBelow hInput hLocal hEmpty hFacts
    f newSlot hFamily hnew hfree
  refine ⟨C,e,hagree,hFacts.2.2.1,?_,?_⟩
  · apply transition_within ht (rootPlainFormulas root) e he
    · intro φ hφ
      exact subformula_mem_rootPlainFormulas (hFormulas.1 (.predicate (.plain φ)) hφ)
    · intro φ' hn φ hφ
      exact subformula_mem_rootPlainFormulas (hFormulas.2 φ' hn (.predicate (.plain φ)) hφ)
  · intro M hn
    obtain ⟨v',hv',_⟩ := T.exists_role_permutation O root hBelow hInput hLocal f
      newSlot hFamily hnew hfree (rootSlot_clockAt_injective root)
    let g := T.successorSlotFrame O root hBelow hInput hLocal hEmpty hFacts
      f newSlot hFamily hnew hfree v' hv' hn
    refine ⟨v',g,?_⟩
    intro c s r hr
    have hc := (g.domain c).mpr ⟨s,r,hr⟩
    apply he c s r
    rw [← selectedNextRole_on_support root T f newSlot M c hc]
    exact hr
end Extension

end
end STLTableau.Section4.SharedSpare
