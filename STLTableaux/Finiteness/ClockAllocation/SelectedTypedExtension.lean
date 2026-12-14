/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.ClockAllocation.RegularLeftAllocation
import STLTableaux.Finiteness.Inventory.SharedRoleInventory
import STLTableaux.Finiteness.Inventory.RootTableauInventory
import STLTableaux.Finiteness.ClockAllocation.InitialSlotFrame

/-! Initialize and extend the frame on the selected derivation. -/
namespace STLTableau.Section4.SharedSpare
open Finiteness Section3
open TruthPartitionIntervals InputOrigins
open scoped STL
local notation "StateForm" => Section3.StateForm
local notation "TransitionForm" => Section3.TransitionForm
noncomputable section
variable {Clock Var : Type*} [DecidableEq Clock]
variable {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    {N M : StateForm Clock Var} {J H Er : MixedJ Clock Var} {W : Set Clock}
    {owned : OwnedPending J N.resets W} {F : TransitionForm Clock Var}
    {O : InputOrigins σ P α k N} {T : SelectedTree O.eligible O.strictClocks owned H Er}
    {root : Formula Var} {u : Sig root}
variable [Infinite Clock]
/-- In the induction, v is a ghost realization of the private role tags.
Only inc appears on the path. -/
def Packed (root : Formula Var) (N : StateForm Clock Var) (inc : Equiv.Perm Clock) : Prop :=
  ∃ (v : Equiv.Perm Clock) (f : SlotFrame (virtual root) N v), Realizes f.role inc

def PackedAt (root : Formula Var) (O : InputOrigins σ P α k N) (inc : Equiv.Perm Clock) : Prop :=
  ∃ (v : Equiv.Perm Clock) (f : SlotFrame (virtual root) N v), SoundFrame O f inc ∧
    UnitCase.Vacant O f ∧ LeftOK f.role

theorem PackedAt.packed {O : InputOrigins σ P α k N} {inc : Equiv.Perm Clock}
    (hp : PackedAt root O inc) : Packed root N inc := by
  obtain ⟨v,f,hs,_⟩ := hp
  exact ⟨v,f,hs.fit⟩

theorem initial (O : InputOrigins σ P α k (plainInitialState (Clock := Clock) root)) :
    PackedAt root O (Equiv.refl Clock) := by
  classical
  let f := plain_initial_slot_frame (virtual (Clock := Clock) root) root (Equiv.refl Clock)
  have hz (u : Sig root) : occ f u = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨_,d,r,h⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hs).1
    cases h
  have room (u : Sig root) : (occ f u).card < res u := by
    rw [hz,Finset.card_empty]
    exact interval_resolution_pos _
  exact ⟨_,f,⟨(fun _ _ _ h => by cases h),fun u _ _ _ => room u,
    (fun _ _ _ h => by cases h)⟩,fun u _ _ _ => room u,fun _ _ h => by cases h⟩

set_option maxHeartbeats 1800000 in
-- The same selected tree supplies typing, fresh allocation and the successor frame.
theorem extend (T : SelectedTree O.eligible O.strictClocks owned H Er)
    (hN : StateFormulasBelow root N)
    (hi : SafeNormalization J (.ofState N)) (hl : ∀ l, l ∈ owned.locals ↔ l ∈ N.locals)
    (hnil : owned.nextInputs = [])
    (facts : SelectedOutputFacts owned ∅ O.strictClocks σ P α k H Er F)
    {inc : Equiv.Perm Clock} (hp : PackedAt root O inc) :
    ∃ (_C : ResolvedCertificate N F) (e : Equiv.Perm Clock),
      (∀ c ∈ (TransitionForm.ofState N).allClocks, e c = inc c) ∧
      F.holds σ P α k ∧ renameTransition e F ∈ finiteRootInventory root ∧
      ∀ M, ∀ hn : F.nextPart = some M, ∀ hk : k.val < P.size,
        PackedAt root (O.successor_origins owned T hl hnil facts hk hn) e := by
  classical
  obtain ⟨v,f,hs,vac,hleft⟩ := hp
  have hb := T.ledger_sources_below root hN hi facts.1 facts.2.1
  obtain ⟨a,ha,hf,har⟩ := choose_slots f
  obtain ⟨e,he,hagree,hfresh⟩ := physical hb hi hl ha hf facts hs har
  let C : ResolvedCertificate N F := ⟨J,H,Er,T.realize,hi,facts.1,facts.2.1⟩
  have hFormulas := T.realize.normalized_formulas_below hi facts.1 root hN
  have ht := T.retrospective_transition_typed O root hb hi hl hnil facts
    f a (family_of ha) (inj_of ha) hf
  have ok := advance_left (T := T) hi hl facts hs har vac hleft
  refine ⟨C,e,hagree,facts.2.2.1,?_,?_⟩
  · apply transition_within ht (rootPlainFormulas root) e he ok
    · intro φ hφ
      exact subformula_mem_rootPlainFormulas (hFormulas.1 (.predicate (.plain φ)) hφ)
    · intro φ' hn φ hφ
      exact subformula_mem_rootPlainFormulas (hFormulas.2 φ' hn (.predicate (.plain φ)) hφ)
  · intro M hn hk
    obtain ⟨v',hv',_⟩ := T.exists_role_permutation O root hb hi hl f
      a (family_of ha) (inj_of ha) hf (rootSlot_clockAt_injective root)
    let g := T.successorSlotFrame O root hb hi hl hnil facts
      f a (family_of ha) (inj_of ha) hf v' hv' hn
    refine ⟨v',g,preserve hb hi hl ha hf facts hs hnil hk hn g rfl he hagree hfresh,
      UnitCase.restore (f := f) hb hi hl ha facts hnil hk hn g rfl,?_⟩
    intro c s h
    exact ok c s ((retrospectiveRoleMap_iff root T hi f a c s 0).2
      ((selectedNextRole_iff root T hi f a M c s 0).1 h).2)

end
end STLTableau.Section4.SharedSpare
