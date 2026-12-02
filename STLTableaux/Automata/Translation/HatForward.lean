/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Automata.Composition.HatProduct

namespace STLTableau.Section4.Tableau
open Section3 HybridAutomaton
variable {Clock Var State Mode Label : Type*} {T : Tableau Clock Var State}
variable {H : HybridAutomaton Mode Label Var} {h : T.TranslationReady} {τ : ℝ}
variable {σ : FiniteSignal Var} {e : T.CanonicalExecution h τ σ}
local notation "A" => T.hatAutomaton h τ
local notation "B" => T.hatProduct H h τ

def hatValue (w : T.HAVar → ℝ) (r : ℝ) : T.HatVar → ℝ := Sum.elim w (fun _ => r)

namespace CanonicalExecution
variable (e)
noncomputable def hatClosed (i : Fin e.n) : Bool :=
  decide (IntervalPartition.singletonMarkers e.time i.castSucc = ●)

theorem hat_marker (i : Fin e.n) :
    (if e.hatClosed i then ● else ○) = IntervalPartition.singletonMarkers e.time i.castSucc := by
  unfold hatClosed
  cases eq : IntervalPartition.singletonMarkers e.time i.castSucc <;> decide

variable (init : ∀ l (q : T.states), (l, q.val) ∈ T.initial → q ∉ T.terminalModes)
include init in
private theorem curve_inv (i : Fin e.n) (u : Set.Icc (0 : ℝ) (e.duration i)) :
    T.HatInvariant τ (T.hatObserve (e.start i).val.1 (e.hatClosed i),
      hatValue (e.curve i u) u.val) := by
  refine ⟨u.property.1, ((e.flow i).2.2.2 u).2.2, e.toTableauExecution.not_terminal init i, ?_, ?_⟩
  · intro m hm
    exact (e.compatible i m hm).trans (e.hat_marker i).symm
  · exact fun _ => ((e.flow i).2.2.2 u).2.1

noncomputable def hatStart (i : Fin e.n) : (A).State :=
  ⟨(T.hatObserve (e.start i).val.1 (e.hatClosed i),hatValue (e.start i).val.2 0), by
    have v := e.curve_inv init i ⟨0, by simp⟩
    rwa [(e.flow i).2.1] at v⟩

noncomputable def hatFinish (i : Fin e.n) : (A).State :=
  ⟨(T.hatObserve (e.finish i).1 (e.hatClosed i),hatValue (e.finish i).2 (e.duration i)), by
    have v := e.curve_inv init i ⟨e.duration i, by simp⟩
    rwa [(e.flow i).2.2.1, (e.flow i).1] at v⟩

theorem hatFlow (i : Fin e.n) : (A).ContinuousStep (e.hatStart init i) (e.hatFinish init i)
    (e.duration i) (fun u => hatValue (e.curve i u) u.val) := by
  refine ⟨congrArg (fun q => T.hatObserve q _) (e.flow i).1, ?_, ?_, ?_⟩
  · exact congrArg (fun w => hatValue w 0) (e.flow i).2.1
  · exact congrArg (fun w => hatValue w (e.duration i)) (e.flow i).2.2.1
  · intro u
    refine ⟨?_, e.curve_inv init i u⟩
    rintro (c | b)
    · exact ((e.flow i).2.2.2 u).1.1 c
    · cases b
      · exact ((e.flow i).2.2.2 u).1.2
      · exact (zero_add u.val).symm

theorem hatClosed_of_zero (i : Fin e.n) (zero : e.duration i = 0) :
    e.hatClosed i = true := by
  apply decide_eq_true
  exact (IntervalPartition.singletonMarkers_compatible e.time e.isolated i
    ((e.duration_zero_iff i).mp zero)).1

end CanonicalExecution

namespace CanonicalSynchronization
variable (d : CanonicalSynchronization H h τ e)
variable (init : ∀ l (q : T.states), (l, q.val) ∈ T.initial → q ∉ T.terminalModes)

noncomputable def hatStart (i : Fin e.n) : (B).State :=
  hatJoin (d.sysStart i) (e.hatStart init i) (d.sysStart_shared i)

noncomputable def hatFinish (i : Fin e.n) : (B).State :=
  hatJoin (d.sysFinish i) (e.hatFinish init i) (d.sysFinish_shared i)

theorem hatInitial : (d.hatStart init ⟨0, e.nonempty⟩).val ∈ (B).initial := by
  apply And.intro d.jointInitial.1
  change (H.rightStateOn A T.hatSystemName T.hatMonitorName (d.hatStart init _)).val ∈ (A).initial
  rw [hatStart, hatJoin_right]
  refine ⟨_, ?_, rfl, e.initial⟩
  change T.hatObserve _ (e.hatClosed _) = T.hatObserve _ true
  simp [CanonicalExecution.hatClosed, IntervalPartition.singletonMarkers]

theorem hatVisit (i : Fin e.n) :
    Relation.ReflTransGen (B).FiniteStep (d.hatStart init i) (d.hatFinish init i) := by
  by_cases zero : e.duration i = 0
  · have same := (e.duration_zero_iff i).mp zero
    have sys : d.sysStart i = d.sysFinish i := d.system.stateAtTime_congr _ _ rfl same
    have mon : e.hatStart init i = e.hatFinish init i := by
      apply Subtype.ext
      have eq := e.toTableauExecution.start_eq_finish_of_zero i zero
      exact Prod.ext (congrArg
        (fun z : T.states × (T.HAVar → ℝ) => T.hatObserve z.1 (e.hatClosed i)) eq)
        (by change hatValue _ 0 = hatValue _ (_ : ℝ); rw [zero, NNReal.coe_zero, ← eq])
    have eq : d.hatStart init i = d.hatFinish init i := by
      apply Subtype.ext
      apply Prod.ext
      · exact Prod.ext (congrArg (fun z : H.State => z.val.1) sys)
          (congrArg (fun z : (A).State => z.val.1) mon)
      · exact congrArg₂ T.hatJoinValue (congrArg (fun z : H.State => z.val.2) sys)
          (congrArg (fun z : (A).State => z.val.2) mon)
    rw [eq]
  · have pos := lt_of_le_of_ne ((show (0 : NNReal) ≤ e.duration i from bot_le)) (Ne.symm zero)
    obtain ⟨γ, sys, shared, _⟩ := d.jointCurve i pos
    exact .single (Or.inr ⟨_, pos, _, hat_join_flow sys (e.hatFlow init i)
      (fun u x => shared u (.inl x))⟩)

theorem hatJump (i : Fin (e.n - 1)) :
    let j : Fin e.n := ⟨i.val, by have := i.isLt; omega⟩
    let k : Fin e.n := ⟨i.val + 1, by have := i.isLt; omega⟩
    (B).DiscreteStep (d.hatFinish init j) (d.hatStart init k) := by
  intro j k
  apply hat_join_jump (d.sysLink i)
  obtain ⟨l, edge, guard, resets, global, _⟩ := e.jump i
  let m := e.hatFinish init j
  let n := e.hatStart init k
  let label : T.HatLabel := .next l
  refine ⟨⟨(m.val.1, label, n.val.1), edge⟩, rfl, rfl, rfl, rfl, ?_,
    ⟨guard, resets⟩, rfl, global, ?_⟩
  · refine ⟨(e.finish_time j).trans_lt (e.toTableauExecution.internal_finish_before i), ?_⟩
    by_cases zero : e.duration j = 0
    · right
      have eq := (e.duration_zero_iff j).mp zero
      have marker := (IntervalPartition.singletonMarkers_compatible e.time e.isolated j eq).2
      exact ⟨by simp [CanonicalExecution.hatFinish, hatValue, hatDwell, zero],
        e.hatClosed_of_zero j zero, by
          change decide (IntervalPartition.singletonMarkers e.time j.succ = ●) = false
          change IntervalPartition.singletonMarkers e.time j.succ = ○ at marker
          simp [marker]⟩
    · left
      refine ⟨lt_of_le_of_ne (e.duration j).coe_nonneg (fun eq => zero (Subtype.ext eq.symm)), ?_⟩
      apply decide_eq_true
      exact IntervalPartition.singletonMarkers_right e.time j
        (fun eq => zero ((e.duration_zero_iff j).mpr eq))
  · intro hz x
    have zero : e.duration j = 0 := Subtype.ext hz
    have idle := d.singletonExit_system_idle i zero
    exact (d.sysStart_shared k x).symm.trans
      (((congrArg (fun s : H.State => s.val.2 x.val) idle).symm).trans (d.sysFinish_shared j x))

theorem hatPrefix (i : Fin e.n) : Relation.ReflTransGen (B).FiniteStep
    (d.hatStart init ⟨0, e.nonempty⟩) (d.hatFinish init i) := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact d.hatVisit init _
  | succ k ih =>
    exact ((ih (by omega)).tail (Or.inl (d.hatJump init ⟨k, by omega⟩))).trans
      (d.hatVisit init _)

end CanonicalSynchronization
end STLTableau.Section4.Tableau
