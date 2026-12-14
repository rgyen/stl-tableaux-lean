/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Correctness.PhysicalTableau

/-! Trace equivalence in both directions on linked paths and recognition for the root. -/
namespace STLTableau.Section4.Compact
open Section3 Finiteness RawFiniteness
noncomputable section
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]
local notation "V" => ClosureState Clock Var
local notation "Seq" => Path Clock (ClosureState Clock Var)
local notation "labs" => Generated.labels (Clock := Clock) (Var := Var)
local notation "fin" => Generated.labels_finite (Clock := Clock) (Var := Var)
variable (X : Set Var) (root : Formula Var)
local notation "Old" => finiteTableau (Clock := Clock) X root
local notation "New" => graph (Clock := Clock) X root
def relabel (label : V → EdgeLabel Clock) : Seq → Seq
  | .last _ s => .last (label s) s
  | .step _ s p => .step (label s) s (relabel label p)

/-- The common path skeleton, before choosing incoming labels. -/
def clean : Seq → Prop
  | .last _ s => safe X root s
  | .step _ s p => safe X root s ∧ s.form.nextPart = some p.firstState.generator ∧ clean p
def tagged (label : V → EdgeLabel Clock) : Seq → Prop
  | .last e s => e = label s
  | .step e s p => e = label s ∧ tagged label p
local notation "orig" => ClosureState.incoming (Clock := Clock) (Var := Var)
local notation "dst" => enter (Clock := Clock) root
omit [DecidableEq Clock] [Infinite Clock] in
@[simp] theorem first (f : V → EdgeLabel Clock) (p : Seq) :
    (relabel f p).firstState = p.firstState := by cases p <;> rfl
omit [DecidableEq Clock] [Infinite Clock] in
@[simp] theorem firstE (f : V → EdgeLabel Clock) (p : Seq) :
    (relabel f p).firstIncoming = f p.firstState := by cases p <;> rfl
omit [DecidableEq Clock] [Infinite Clock] in
@[simp] theorem last (f : V → EdgeLabel Clock) (p : Seq) :
    (relabel f p).lastState = p.lastState := by
  induction p with
  | last => rfl
  | step e s p ih => exact ih
omit [DecidableEq Clock] [Infinite Clock] in
theorem identity (f : V → EdgeLabel Clock) (p : Seq) (h : tagged f p) : relabel f p = p := by
  induction p with
  | last e s => exact congrArg (fun u => Path.last u s) h.symm
  | step e s p ih => rw [relabel,← h.1,ih h.2]
theorem headSafe (p : Seq) (h : clean X root p) : safe X root p.firstState := by
  cases p with
  | last => exact h
  | step => exact h.1

theorem fromNew (p : Seq) (v : p.valid New)
    (hi : p.firstIncoming = dst p.firstState) : clean X root p ∧ tagged dst p := by
  induction p with
  | last => exact ⟨v,hi⟩
  | step e s p ih =>
    obtain ⟨h,t⟩ := ih v.2.1 v.2.2.2.2.2
    exact ⟨⟨v.1,v.2.2.2.2.1,h⟩,hi,t⟩

theorem fromOld (p : Seq) (v : p.valid Old) (g : Subgraph.AllStates {s | Good root s} p)
    (l : RawPairedTableau.Linked p) : clean X root p ∧ tagged orig p := by
  induction p with
  | last => exact ⟨⟨v,g⟩,l⟩
  | step e s p ih =>
    obtain ⟨h,t⟩ := ih v.2.1 g.2 l.2.2
    exact ⟨⟨⟨v.1,g.1⟩,l.2.1,h⟩,l.1,t⟩

/-- Rebuild both paths from the same sequence of admissible vertices. -/
theorem paths (p : Seq) (h : clean X root p) :
    (relabel orig p).valid Old ∧ (relabel dst p).valid New := by
  induction p with
  | last e s => exact ⟨h.1,h⟩
  | step e s p ih =>
    obtain ⟨o,n⟩ := ih h.2.2
    have t := headSafe X root p h.2.2
    have a := h.1.1
    refine ⟨⟨a,o,?_⟩,h.1,n,?_⟩
    · rw [first,firstE]
      exact ⟨⟨a.1,t.1.1,_,h.2.1,t.1.1.2,rfl⟩,a,t.1⟩
    · rw [first,firstE]
      exact ⟨h.1,t,h.2.1,rfl⟩

/-- The induction compares traces for two possibly different valuations. -/
theorem trace (p : Seq) (h : clean X root p) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α β : ClockValuation Clock)
    (j : STLTableau.Judgement.Position P) (ha : agree root p.firstState.generator α β) :
    ((relabel orig p).trace labs fin).holds σ P α j ↔
      ((relabel dst p).trace labs fin).holds σ P β j := by
  induction p generalizing α β j with
  | last e s => exact same h ha σ P j
  | step e s p ih =>
    simp only [relabel,Path.trace,Trace.holds,Trace.holdsWith]
    refine and_congr (same h.1 ha σ P j) ?_
    by_cases hj : j.val < P.size
    · simp only [dif_pos hj]
      exact ih h.2.2 _ _ _ (transport h.1 h.2.1 ha _)
    simp only [dif_neg hj]

theorem init (p : Seq) (h : clean X root p) (hg : p.firstState.generator = plainInitialState root) :
    (relabel orig p).run Old ∧ (relabel dst p).run New := by
  obtain ⟨o,n⟩ := paths X root p h
  have a := headSafe X root p h
  refine ⟨⟨o,?_⟩,n,?_⟩ <;> rw [first,firstE]
  · exact ⟨⟨a.1.1,by rw [←hg];exact a.1.1.2,rfl⟩,a.1⟩
  exact ⟨a,hg,rfl⟩

theorem initialAgree (p : Seq) (hg : p.firstState.generator = plainInitialState root)
    (α β : ClockValuation Clock) : agree root p.firstState.generator α β := by
  rw [hg]
  intro c hc
  simp [plainInitialState,Section3.StateForm.ofLocal,Section3.StateForm.freeClocks,
    Section3.StateForm.guardClocks,Section3.StateForm.localClocks,Local.freeClocks,
    Local.toJudgement,Section3.Judgement.freeClocks] at hc

/-- Every accepting run of the compiled graph lifts without stability. -/
theorem recover (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (h : (New).recognizes fin σ P) : (Old).recognizes fin σ P := by
  obtain ⟨p,hr,ha,ht⟩ := h
  obtain ⟨ok,tag⟩ := fromNew X root p hr.1 hr.2.2.2
  have hg := hr.2.2.1
  have run := (init X root p ok hg).1
  refine ⟨relabel orig p,run,⟨run.1,?_⟩,?_⟩
  · rw [last]; exact ⟨ha.2.1,ha.2.2.1⟩
  intro α
  apply (trace X root p ok σ P α α _ (initialAgree root p hg α α)).mpr
  rw [identity _ _ tag];exact ht α

/-- The same selected path works for all initial physical valuations. -/
theorem complete (ready : root.MixedReady) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (stable : σ.StablePartition root P)
    (truth : σ.Satisfies root ⟨0, le_rfl, σ.horizon_pos⟩) : (New).recognizes fin σ P := by
  let α : ClockValuation Clock := fun _ => 0
  let k : STLTableau.Judgement.Position P := ⟨0,by omega⟩
  have plain : Judgement.holds σ P α k (.predicate (.plain root)) := by
    change if h : 0 < P.size then _ else False
    simp only [dif_pos (Generated.partition_size_pos σ P)]
    intro t ht
    exact ((stable ⟨0,Generated.partition_size_pos σ P⟩).stable
      ⟨0,le_rfl,σ.horizon_pos⟩ t (Generated.zero_mem_first_interval σ P) ht).mp truth
  obtain ⟨p,hr,ha,hs,_,hc,link,hg⟩ :=
    finiteTableau_linked_path X root ready σ P α k plain stable
  obtain ⟨ok,tag⟩ := fromOld X root p hr.1 hc link
  have run := (init X root p ok hg).2
  refine ⟨relabel dst p,run,⟨run.1,?_⟩,?_⟩
  · rw [last]
    exact ⟨ha.2.1,ha.2.2,Subgraph.last_mem hc⟩
  intro β
  apply (trace X root p ok σ P α β _ (initialAgree root p hg α β)).mp
  rw [identity _ _ tag]
  exact Generated.atomic_trace_of_fullTrace p σ P α k hs

theorem same_recognition (ready : root.MixedReady) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (stable : σ.StablePartition root P) :
    (New).recognizes fin σ P ↔ (Old).recognizes fin σ P :=
  ⟨recover X root σ P, fun h => complete X root ready σ P stable (finiteTableau_sound X root σ P h)⟩

theorem recognizes_iff (ready : root.MixedReady) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (stable : σ.StablePartition root P) :
    (New).recognizes fin σ P ↔ σ.Satisfies root ⟨0,le_rfl,σ.horizon_pos⟩ :=
  (same_recognition X root ready σ P stable).trans
    (finiteTableau_recognizes_iff X root ready σ P stable)

theorem recognizes_normalized_input (φ : Formula.NormalizedInput Var) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (stable : σ.StablePartition φ.val P) :
    (graph (Clock := Clock) X φ.val).recognizes fin σ P ↔
      σ.Satisfies φ.val ⟨0, le_rfl, σ.horizon_pos⟩ :=
  recognizes_iff X φ.val φ.property.mixedReady σ P stable

end
end STLTableau.Section4.Compact
