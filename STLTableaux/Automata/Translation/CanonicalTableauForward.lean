import STLTableaux.Automata.Translation.CanonicalTableauExecution
import STLTableaux.Automata.Recognition.ForwardVisits
import STLTableaux.Tableau.Traces.TracePrefixTransport
import STLTableaux.Automata.Recognition.PrelimBoundedPartition
import STLTableaux.Automata.Recognition.ClosedFlowAtoms
import STLTableaux.Automata.Composition.CanonicalTableauComposition

/-! Realize the accepting path of a recognizing partition. The standalone
translation uses its original boundary times; the synchronized construction
also certifies compatibility with the induced partition. -/

namespace STLTableau.Section4
open Section3
variable {Clock Var State : Type*}

namespace Path

def edgesCount : Path Clock State → ℕ
  | .last _ _ => 0
  | .step _ _ tail => tail.edgesCount + 1

private def incomingAt : (p : Path Clock State) → Fin (p.edgesCount+1) → EdgeLabel Clock
  | .last l _, _ => l
  | .step l _ p, i => Fin.cases l p.incomingAt i

private def stateAt : (p : Path Clock State) → Fin (p.edgesCount+1) → State
  | .last _ q, _ => q
  | .step _ q p, i => Fin.cases q p.stateAt i

private theorem ofIndexed_self (p : Path Clock State) :
    Path.ofIndexed p.edgesCount p.incomingAt p.stateAt = p := by
  induction p with
  | last => rfl
  | step l q p ih =>
    change Path.step l q (Path.ofIndexed p.edgesCount p.incomingAt p.stateAt) = _
    rw [ih]

private theorem valid_stateAt {T : Tableau Clock Var State} (p : Path Clock State)
    (hv : p.valid T) (i : Fin (p.edgesCount+1)) : p.stateAt i ∈ T.states := by
  induction p with
  | last => exact hv
  | step l q p ih =>
    exact Fin.cases (motive := fun j => (Path.step l q p).stateAt j ∈ T.states)
      hv.1 (fun j => ih hv.2.1 j) i

private theorem incoming_zero (p : Path Clock State) : p.incomingAt 0 = p.firstIncoming := by
  cases p <;> rfl

private theorem state_zero (p : Path Clock State) : p.stateAt 0 = p.firstState := by
  cases p <;> rfl

private theorem state_last (p : Path Clock State) : p.stateAt (Fin.last p.edgesCount) = p.lastState := by
  rw [← Path.ofIndexed_lastState p.edgesCount p.incomingAt p.stateAt, p.ofIndexed_self]

private theorem valid_edgeAt {T : Tableau Clock Var State} (p : Path Clock State)
    (hv : p.valid T) (i : Fin p.edgesCount) :
    (p.stateAt i.castSucc,p.incomingAt i.succ,p.stateAt i.succ) ∈ T.edges := by
  induction p with
  | last => exact Fin.elim0 i
  | step l q p ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change (q,p.incomingAt 0,p.stateAt 0) ∈ T.edges
      simpa only [p.incoming_zero,p.state_zero] using hv.2.2
    · exact ih hv.2.1 j

private theorem trace_length (p : Path Clock State) (T : Tableau Clock Var State)
    (hf : ∀ s, (T.label s).Finite) : (p.trace T.label hf).length = p.edgesCount+1 := by
  have hh := Path.ofIndexed_trace_length T.label hf p.edgesCount p.incomingAt p.stateAt
  rw [p.ofIndexed_self] at hh
  exact hh

private theorem trace_schedule {T : Tableau Clock Var State} (p : Path Clock State)
    (hf : ∀ s, (T.label s).Finite) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (sat : (p.trace T.label hf).holds σ P α k) :
    ∃ ν : Fin (p.edgesCount+1) → ClockValuation Clock,
      ∃ length : k.val + p.edgesCount ≤ P.size, ν 0 = α ∧
      (∀ i, ∀ g ∈ (p.incomingAt i).guards, g.holds (ν i)) ∧
      (∀ i, ∀ l ∈ T.label (p.stateAt i),
        l.holds σ P ((p.incomingAt i).resets.apply (ν i)) ⟨k.val+i.val,by
          have := i.isLt; omega⟩) ∧
      (∀ i : Fin p.edgesCount, ν i.succ = ClockResetSet.elapse
        ((p.incomingAt i.castSucc).resets.apply (ν i.castSucc))
        (STLTableau.Judgement.duration P ⟨k.val+i.val,by have := i.isLt; omega⟩)) := by
  induction p generalizing α k with
  | last l q =>
    have length : k.val + (Path.last l q).edgesCount ≤ P.size := by
      have := k.isLt
      change k.val + 0 ≤ P.size
      omega
    refine ⟨fun _ => α,length,rfl,fun _ => sat.1,?_,?_⟩
    · intro i
      have hi : i.val = 0 := by have := i.isLt; change i.val < 1 at this; omega
      change ∀ a ∈ T.label q, a.holds σ P (l.resets.apply α) ⟨k.val+i.val,_⟩
      simpa only [hi,Nat.add_zero] using sat.2
    · intro i; exact Fin.elim0 i
  | step l q p ih =>
    have hk : k.val < P.size := by
      by_contra hn
      have hbad := sat.2
      simp only [dif_neg hn] at hbad
    let next := ClockResetSet.elapse (l.resets.apply α) (STLTableau.Judgement.duration P ⟨k.val,hk⟩)
    have ht : (p.trace T.label hf).holds σ P next ⟨k.val+1,by omega⟩ := by
      have tail := sat.2
      rw [dif_pos hk] at tail
      exact tail
    obtain ⟨ν,hlen,ν0,hg,hl,hn⟩ := ih next ⟨k.val+1,by omega⟩ ht
    have length : k.val + (Path.step l q p).edgesCount ≤ P.size := by
      change k.val + 1 + p.edgesCount ≤ P.size at hlen
      change k.val + (p.edgesCount + 1) ≤ P.size
      omega
    refine ⟨Fin.cases α ν,length,rfl,?_,?_,?_⟩
    · intro i
      refine Fin.cases sat.1.1 (fun j => hg j) i
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change ∀ a ∈ T.label q, a.holds σ P (l.resets.apply α) ⟨k.val+0,_⟩
        simpa only [Nat.add_zero] using sat.1.2
      · change ∀ a ∈ T.label (p.stateAt j), a.holds σ P
          ((p.incomingAt j).resets.apply (ν j)) ⟨k.val+(j.val+1),_⟩
        simpa only [Nat.add_assoc,Nat.add_comm 1 j.val] using hl j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change ν 0 = ClockResetSet.elapse (l.resets.apply α) (STLTableau.Judgement.duration P ⟨k.val+0,_⟩)
        simpa only [Nat.add_zero] using ν0
      · change ν j.succ = ClockResetSet.elapse ((p.incomingAt j.castSucc).resets.apply (ν j.castSucc))
          (STLTableau.Judgement.duration P ⟨k.val+(j.val+1),_⟩)
        simpa only [Nat.add_assoc,Nat.add_comm 1 j.val] using hn j

end Path

namespace Tableau
open HybridAutomaton
variable (T : Tableau Clock Var State) (h : T.TranslationReady)
variable (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
local notation "A" => T.canonicalAutomaton h σ.horizon

/-- A positive interval starts open precisely when the preceding piece is
a singleton. The first piece is closed by ordinary partition geometry. -/
def CanonicalBoundaryForms : Prop :=
  ∀ i : Fin (P.size-1),
    (P.interval ⟨i.val+1,by have := i.isLt; omega⟩).leftBoundary =
      if (P.interval ⟨i.val,by have := i.isLt; omega⟩).left =
          (P.interval ⟨i.val,by have := i.isLt; omega⟩).right then ○ else ●

private def visitValue (t : ℝ) (α : ClockValuation Clock) (x : Var → ℝ) : T.HAVar → ℝ
  | .inl v => x v.val
  | .inr (.inl c) => α c.val
  | .inr (.inr ()) => t

private def curveValue (s : T.HAVar → ℝ) (u : ℝ) (x : T.realVariables → ℝ) : T.HAVar → ℝ
  | .inl v => x v
  | .inr c => s (.inr c) + u

private theorem invariant_of_atoms (q : T.states) (v : T.HAVar → ℝ)
    (bound : v T.globalClock < σ.horizon)
    (atoms : ∀ a, Local.predicate (.plain (.atom a)) ∈ T.label q.val → T.atomHolds a v) :
    (q,v) ∈ (A).invariant := ⟨atoms,fun _ => bound⟩

private structure Schedule where
  n : ℕ
  nonempty : 0 < n
  count : n ≤ P.size
  q : Fin n → T.states
  incoming : Fin n → EdgeLabel Clock
  ν : Fin n → ClockValuation Clock
  initial : (incoming ⟨0,nonempty⟩,(q ⟨0,nonempty⟩).val) ∈ T.initial
  edge : ∀ j : Fin (n-1),
    ((q ⟨j.val,by have := j.isLt; omega⟩).val,
      incoming ⟨j.val+1,by have := j.isLt; omega⟩,
      (q ⟨j.val+1,by have := j.isLt; omega⟩).val) ∈ T.edges
  guards : ∀ i, ∀ g ∈ (incoming i).guards, g.holds (ν i)
  labels : ∀ i, ∀ l ∈ T.label (q i).val,
    l.holds σ P ((incoming i).resets.apply (ν i)) ⟨i.val,by have := i.isLt; omega⟩
  clock_step : ∀ j : Fin (n-1), ν ⟨j.val+1,by have := j.isLt; omega⟩ =
    ClockResetSet.elapse ((incoming ⟨j.val,by have := j.isLt; omega⟩).resets.apply
      (ν ⟨j.val,by have := j.isLt; omega⟩))
      (STLTableau.Judgement.duration P ⟨j.val,by have := j.isLt; omega⟩)
  final : q ⟨n-1,by omega⟩ ∈ T.goalModes ∨ n = P.size ∧ ∃ (l : EdgeLabel Clock) (s : T.states),
    ((q ⟨n-1,by omega⟩).val,l,s.val) ∈ T.edges ∧ T.EndGoal s ∧
    ∀ g ∈ l.guards, g.holds (ClockResetSet.elapse
      ((incoming ⟨n-1,by omega⟩).resets.apply (ν ⟨n-1,by omega⟩))
      (STLTableau.Judgement.duration P ⟨n-1,by omega⟩))

private theorem path_schedule (hf : ∀ s, (T.label s).Finite) (p : Path Clock State)
    (run : p.run T) (acc : p.accepting T)
    (sat : (p.trace T.label hf).holds σ P (fun _ => 0) ⟨0,by omega⟩) :
    Nonempty (Schedule T σ P) := by
  obtain ⟨ν,hlen,_,guards,labels,clock_step⟩ := p.trace_schedule hf σ P (fun _ => 0) ⟨0,by omega⟩ sat
  have hle : p.edgesCount ≤ P.size := by simpa only [Fin.val_zero,Nat.zero_add] using hlen
  have final : p.stateAt (Fin.last p.edgesCount) ∈ T.final := by
    rw [p.state_last]; exact acc.2
  have init : (p.incomingAt 0,p.stateAt 0) ∈ T.initial := by
    rw [p.incoming_zero,p.state_zero]; exact run.2
  by_cases hi : p.edgesCount < P.size
  · let n := p.edgesCount+1
    have last : (⟨n-1,by dsimp [n]; omega⟩ : Fin (p.edgesCount+1)) = Fin.last p.edgesCount :=
      Fin.ext (by simp [n])
    refine ⟨{ n := n
              nonempty := Nat.succ_pos _
              count := Nat.succ_le_of_lt hi
              q := fun i => ⟨p.stateAt i,p.valid_stateAt run.1 i⟩
              incoming := p.incomingAt
              ν := ν
              initial := init
              edge := ?_
              guards := guards
              labels := ?_
              clock_step := ?_
              final := ?_ }⟩
    · intro j; exact p.valid_edgeAt run.1 ⟨j.val,by have := j.isLt; dsimp [n] at *; omega⟩
    · intro i; simpa only [Fin.val_zero,Nat.zero_add] using labels i
    · intro j
      have hh := clock_step ⟨j.val,by have := j.isLt; dsimp [n] at *; omega⟩
      simp only [Nat.zero_add] at hh
      exact hh
    · exact Or.inl (by change p.stateAt ⟨n-1,_⟩ ∈ T.final; rw [last]; exact final)
  · have size : p.edgesCount = P.size := by omega
    have nz : 0 < p.edgesCount := size.symm ▸ P.size_pos_of_domain_nonempty
      (show σ.domain.Nonempty from ⟨0,le_rfl,σ.horizon_pos⟩)
    let n := p.edgesCount
    let last : Fin n := ⟨n-1,by dsimp [n]; omega⟩
    let target : T.states := ⟨p.stateAt (Fin.last n),p.valid_stateAt run.1 _⟩
    have endpoint : T.EndGoal target := (T.endGoal_iff target σ P
        ((p.incomingAt (Fin.last n)).resets.apply (ν (Fin.last n)))).2
      ⟨final,by
        intro l hl
        have hh := labels (Fin.last n) l hl
        have he : (⟨0 + (Fin.last n).val,by dsimp [n]; omega⟩ : STLTableau.Judgement.Position P) =
            ⟨P.size,by omega⟩ := Fin.ext (by simpa only [Nat.zero_add,Fin.val_last] using size)
        exact he ▸ hh⟩
    refine ⟨{ n := n
              nonempty := nz
              count := hle
              q := fun i => ⟨p.stateAt i.castSucc,p.valid_stateAt run.1 i.castSucc⟩
              incoming := fun i => p.incomingAt i.castSucc
              ν := fun i => ν i.castSucc
              initial := init
              edge := ?_
              guards := fun i => guards i.castSucc
              labels := ?_
              clock_step := ?_
              final := ?_ }⟩
    · intro j; exact p.valid_edgeAt run.1 ⟨j.val,by have := j.isLt; dsimp [n] at *; omega⟩
    · intro i; simpa only [Fin.val_zero,Nat.zero_add,Fin.val_castSucc] using labels i.castSucc
    · intro j
      have hh := clock_step ⟨j.val,by have := j.isLt; dsimp [n] at *; omega⟩
      simp only [Nat.zero_add] at hh
      exact hh
    · have he : last.succ = Fin.last n := Fin.ext (by change n-1+1=n; omega)
      refine Or.inr ⟨size,p.incomingAt (Fin.last n),target,?_,endpoint,?_⟩
      · simpa only [he] using p.valid_edgeAt run.1 last
      · intro g hg
        have hg' := guards (Fin.last n) g hg
        have hn := clock_step last
        rw [he] at hn
        rw [hn] at hg'
        simpa only [Fin.val_zero,Nat.zero_add] using hg'

private theorem build_execution
    (s : Schedule T σ P)
    (sample : ∀ i : Fin P.size, (u : Set.Icc (0 : ℝ) (STLTableau.Judgement.duration P i)) →
      Var → ℝ)
    (entry : ∀ i, sample i ⟨0,by simp⟩ = σ.value (pieceEntry σ P i))
    (observed : ∀ i (u : Set.Icc (0 : ℝ) (STLTableau.Judgement.duration P i))
      (hu : u.val < STLTableau.Judgement.duration P i),
      sample i u = σ.value (pieceTime σ P i ⟨u.val,u.property.1,hu⟩))
    (safe : ∀ (i : Fin s.n) (u : Set.Icc (0 : ℝ)
      (STLTableau.Judgement.duration P ⟨i.val,i.isLt.trans_le s.count⟩)) a,
      Local.predicate (.plain (.atom a)) ∈ T.label (s.q i).val →
      a.Holds (sample ⟨i.val,i.isLt.trans_le s.count⟩ u)) :
    ∃ e : T.TableauExecution h σ.horizon σ, e.goal ∧ e.n = s.n ∧
      ∃ count : e.n ≤ P.size,
        (∀ i : Fin e.n, (P.interval ⟨i.val,i.isLt.trans_le count⟩).left = e.time i.castSucc ∧
          (P.interval ⟨i.val,i.isLt.trans_le count⟩).right = e.time i.succ) ∧
        (∀ (i : Fin e.n) (u : Set.Icc (0 : ℝ) (e.duration i)) (x : T.realVariables),
          ∃ v : Set.Icc (0 : ℝ) (STLTableau.Judgement.duration P ⟨i.val,i.isLt.trans_le count⟩),
            v.val = u.val ∧ e.curve i u (.inl x) = sample ⟨i.val,i.isLt.trans_le count⟩ v x.val) ∧
        (CanonicalBoundaryForms σ P → e.BoundaryCompatible) := by
  classical
  let j (i : Fin s.n) : Fin P.size := ⟨i.val,i.isLt.trans_le s.count⟩
  let last : Fin s.n := ⟨s.n-1,by have := s.nonempty; omega⟩
  let b (i : Fin (s.n+1)) : ℝ := Fin.lastCases (motive := fun _ => ℝ) (P.interval (j last)).right
    (fun i => (P.interval (j i)).left) i
  have bl (i : Fin s.n) : b i.castSucc = (P.interval (j i)).left := by simp [b]
  have br (i : Fin s.n) : b i.succ = (P.interval (j i)).right := by
    by_cases hi : i.val+1 < s.n
    · let k : Fin s.n := ⟨i.val+1,hi⟩
      have he : i.succ = k.castSucc := rfl
      rw [he,bl]
      exact (P.adjacent_right_eq_left (j i) (hi.trans_le s.count)).symm
    · have he : i = last := Fin.ext (by change i.val = s.n-1; have := i.isLt; omega)
      have hs : i.succ = Fin.last s.n := Fin.ext (by have := i.isLt; simp; omega)
      rw [he]
      simpa [b,he] using congrArg b hs
  have b0 : b 0 = 0 := by
    exact (bl ⟨0,s.nonempty⟩).trans
      (P.first_left_eq_domain_left (s.nonempty.trans_le s.count) σ.horizon_pos)
  have bm : Monotone b := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    rw [bl,br]
    exact P.left_le_right (j i)
  have bisol : IntervalPartition.IsolatedSingletons b := by
    intro i hi hz hn
    have z : (P.interval (j i)).right = (P.interval (j i)).left := by
      rw [← bl,← br]; exact hz.symm
    let k : Fin s.n := ⟨i.val+1,hi⟩
    have z' : (P.interval (j k)).right = (P.interval (j k)).left := by
      rw [← bl,← br]; exact hn.symm
    exact P.adjacent_not_both_zero_width (j i) (hi.trans_le s.count) z z'
  let seed (i : Fin s.n) := T.visitValue (P.interval (j i)).left
    ((s.incoming i).resets.apply (s.ν i)) (σ.value (pieceEntry σ P (j i)))
  let γ (i : Fin s.n) (u : Set.Icc (0 : ℝ) (STLTableau.Judgement.duration P (j i))) :=
    T.curveValue (seed i) u.val (fun x => sample (j i) u x.val)
  have leftBefore (i : Fin s.n) : (P.interval (j i)).left < σ.horizon := by
    have bound := (pieceEntry σ P (j i)).property.2
    change (P.interval (j i)).left < σ.horizon at bound
    exact bound
  have inv (i : Fin s.n) (u : Set.Icc (0 : ℝ) (STLTableau.Judgement.duration P (j i)))
      (before : (P.interval (j i)).left + u.val < σ.horizon) :
      (s.q i,γ i u) ∈ (A).invariant := by
    apply T.invariant_of_atoms h σ (s.q i) _ before
    intro p hp
    exact (T.atomHolds_iff p _ (sample (j i) u) (h.atom_variables _ (s.q i).property p hp)
      (fun _ => rfl)).2 (safe i u p hp)
  let a (i : Fin s.n) : (A).State := ⟨(s.q i,γ i ⟨0,by simp⟩),
    inv _ _ (by simpa only [add_zero] using leftBefore i)⟩
  let f (i : Fin s.n) : T.states × (T.HAVar → ℝ) :=
    (s.q i,γ i ⟨STLTableau.Judgement.duration P (j i),by simp⟩)
  have hstart (i : Fin s.n) : (a i).val = (s.q i,seed i) := by
    refine Prod.ext rfl ?_
    funext x
    rcases x with x | x
    · exact congrFun (entry (j i)) x.val
    · simp [a,γ,curveValue]
  have endGlobal (i : Fin s.n) : (f i).2 T.globalClock = (P.interval (j i)).right := by
    change (P.interval (j i)).left +
      ((P.interval (j i)).right - (P.interval (j i)).left) = (P.interval (j i)).right
    ring
  have hf (i : Fin s.n) : T.CanonicalFlow h σ.horizon (a i).val (f i)
      (STLTableau.Judgement.duration P (j i)) (γ i) := by
    refine ⟨rfl,rfl,rfl,?_⟩
    intro u
    refine ⟨⟨fun c => ?_,?_⟩,?_⟩
    · rw [hstart i]; rfl
    · rw [hstart i]; rfl
    · intro before
      apply inv
      have upper := u.property.2
      change u.val ≤ (P.interval (j i)).right - (P.interval (j i)).left at upper
      have horizon := P.right_le_domain_right (j i)
      rcases before with interior | early
      · change u.val < (P.interval (j i)).right - (P.interval (j i)).left at interior
        linarith
      · rw [endGlobal] at early
        exact (by linarith : (P.interval (j i)).left + u.val ≤ (P.interval (j i)).right).trans_lt
          (lt_of_le_of_ne horizon early)
  have hobs (i : Fin s.n) (u : Set.Icc (0 : ℝ) (STLTableau.Judgement.duration P (j i)))
      (hu : u.val < STLTableau.Judgement.duration P (j i)) (x : T.realVariables) :
      γ i u (.inl x) = σ.value (pieceTime σ P (j i) ⟨u.val,u.property.1,hu⟩) x.val :=
    congrFun (observed _ _ hu) _
  have endClock (i : Fin s.n) (c : T.clocks) : (f i).2 (.inr (.inl c)) =
      (ClockResetSet.elapse ((s.incoming i).resets.apply (s.ν i))
        (STLTableau.Judgement.duration P (j i)) c.val : ℝ) := by
    have eq := ((hf i).2.2.2 ⟨STLTableau.Judgement.duration P (j i),by simp⟩).1.1 c
    rw [(hf i).2.2.1,hstart i] at eq
    exact eq
  have entryMode (i : Fin s.n) : (a i).val.1 = s.q i := congrArg Prod.fst (hstart i)
  have exitMode (i : Fin s.n) : (f i).1 = s.q i := ((hf i).1).symm.trans (entryMode i)
  let v0 := T.visitValue 0 (s.ν ⟨0,s.nonempty⟩) (σ.value ⟨0,le_rfl,σ.horizon_pos⟩)
  let i0 : Fin s.n := ⟨0,s.nonempty⟩
  have firstTime : (P.interval (j i0)).left = 0 := (bl i0).symm.trans b0
  have firstSample : pieceEntry σ P (j i0) = ⟨0,le_rfl,σ.horizon_pos⟩ := Subtype.ext firstTime
  have initReset : (a i0).val.2 = T.initialReset (s.incoming i0).resets v0 := by
    rw [hstart i0]
    dsimp only [seed]
    rw [firstTime,firstSample]
    funext x
    rcases x with x | (c | ⟨⟩)
    · rfl
    · exact (T.reset_clock_agrees _ _ _ (fun _ => rfl) c).symm
    · rfl
  have initEdge : (s.incoming i0,(a i0).val.1.val) ∈ T.initial := by
    rw [entryMode]; exact s.initial
  have initGuard : T.guardsHold (s.incoming i0) v0 :=
    (T.guardsHold_iff _ _ _ (h.initial_guards _ initEdge) (fun _ => rfl)).2 (s.guards i0)
  let e : T.TableauExecution h σ.horizon σ := {
    n := s.n
    nonempty := s.nonempty
    time := b
    first_zero := b0
    monotone := bm
    isolated := bisol
    starts_before_horizon := by
      intro i
      rw [bl]
      exact leftBefore i
    stop_le := by simpa [b] using P.right_le_domain_right (j last)
    horizon := rfl
    start := a
    finish := f
    initial := ⟨_,initEdge,v0,initGuard,initReset⟩
    initialLabel := s.incoming i0
    initialValue := v0
    initial_edge := initEdge
    initial_guard := initGuard
    initial_reset := initReset
    entry_observation := by
      intro i t ht x
      rw [hstart i]
      exact congrArg (fun u : σ.Time => σ.value u x.val) (Subtype.ext (ht.trans (bl i)))
    duration := fun i => STLTableau.Judgement.duration P (j i)
    duration_eq := by intro i; rw [bl,br]; rfl
    curve := γ
    flow := hf
    jump := by
      intro k
      let i : Fin s.n := ⟨k.val,by have := k.isLt; omega⟩
      let i' : Fin s.n := ⟨k.val+1,by have := k.isLt; omega⟩
      have edge := s.edge k
      have clk : s.ν i' = ClockResetSet.elapse ((s.incoming i).resets.apply (s.ν i))
          (STLTableau.Judgement.duration P (j i)) := s.clock_step k
      have he : ((f i).1.val,s.incoming i',(a i').val.1.val) ∈ T.edges := by
        rw [exitMode,entryMode]; exact edge
      refine ⟨s.incoming i',he,?_,?_,?_,?_⟩
      · apply (T.guardsHold_iff _ _ (s.ν i') (h.edge_guards _ he) ?_).2 (s.guards i')
        intro c; rw [clk]; exact endClock i c
      · intro c
        have clocks (c : T.clocks) : (f i).2 (.inr (.inl c)) = (s.ν i' c.val : ℝ) := by
          rw [clk]; exact endClock i c
        rw [T.reset_clock_agrees _ _ _ clocks c]
        change (a i').val.2 (.inr (.inl c)) = _
        rw [hstart i']; rfl
      · change (a i').val.2 T.globalClock = (f i).2 T.globalClock
        rw [hstart i',endGlobal i]
        exact (P.adjacent_right_eq_left (j i) (j i').isLt).symm
      · intro terminal
        change (a i').val.1 ∈ T.terminalModes at terminal
        rw [entryMode] at terminal
        have impossible : (j i').val = P.size := s.labels i' .terminal terminal
        exact ((j i').isLt.ne impossible).elim
    observes := by
      intro i t ht x
      have duration : (STLTableau.Judgement.duration P (j i) : ℝ) = b i.succ - b i.castSucc := by
        rw [br,bl]; rfl
      let u : Set.Icc (0 : ℝ) (STLTableau.Judgement.duration P (j i)) :=
        ⟨t.val-b i.castSucc,by constructor <;> linarith [ht.1,ht.2,duration]⟩
      have hu : u.val < (STLTableau.Judgement.duration P (j i) : ℝ) := by
        dsimp [u]; linarith [ht.2,duration]
      have he : pieceTime σ P (j i) ⟨u.val,u.property.1,hu⟩ = t :=
        Subtype.ext (by change (P.interval (j i)).left + (t.val-b i.castSucc) = t.val; rw [bl]; ring)
      exact ((hobs i u hu x).trans (congrArg (fun z : σ.Time => σ.value z x.val) he)).symm }
  refine ⟨e,?_,rfl,s.count,fun i => ⟨(bl i).symm,(br i).symm⟩,?_,?_⟩
  · rcases s.final with ordinary | ⟨full,l,q,edge,endGoal,guards⟩
    · left
      change (f last).1 ∈ T.goalModes
      rwa [exitMode last]
    · have t : (P.interval (j last)).right = σ.horizon :=
        P.last_right_eq_domain_right (j last) (by
          change s.n-1+1 = P.size; have := s.nonempty; omega)
      have edge' : ((f last).1.val,l,q.val) ∈ T.edges := by
        simpa only [exitMode last] using edge
      have guard := (T.guardsHold_iff _ _ _ (h.edge_guards _ edge) (endClock last)).2 guards
      exact Or.inr ⟨_,T.horizon_entry h σ.horizon (f last) ((endGlobal last).trans t) l q edge' guard endGoal⟩
  · intro i u x
    exact ⟨u,rfl,rfl⟩
  · intro canonical
    have marker (i : Fin s.n) :
        IntervalPartition.singletonMarkers b i.castSucc = (P.interval (j i)).leftBoundary := by
      obtain ⟨k,hk⟩ := i
      cases k with
      | zero =>
        exact (IntervalPartition.singletonMarkers_first b).trans
          (P.first_leftBoundary_closed (s.nonempty.trans_le s.count) σ.horizon_pos).symm
      | succ k =>
        let prev : Fin s.n := ⟨k,by omega⟩
        have eq : (⟨k+1,hk⟩ : Fin s.n).castSucc = ⟨prev.val+1,by omega⟩ := rfl
        rw [eq,IntervalPartition.singletonMarkers_succ b prev]
        change (if b prev.castSucc = b prev.succ then ○ else ●) = _
        rw [bl,br]
        exact (canonical ⟨k,by have := s.count; omega⟩).symm
    intro i m hm
    change Local.marker m ∈ T.label (a i).val.1.val at hm
    rw [entryMode] at hm
    exact (T.piece_entry_markers σ P (j i) (s.q i) _ (s.labels i) m hm).trans (marker i).symm

/-- Used in Lemma 5.5(1). Follow the given partition boundaries and execute
the accepting path's guards and resets. A final singleton ends the
execution at its observed point. -/
theorem forward_of_recognized (φ : Formula Var) (hw : SignalAtomRightContinuous σ φ)
    (hf : ∀ s, (T.label s).Finite)
    (recognized : T.recognizes hf σ P)
    (input : ∀ (q : T.states) a, Local.predicate (.plain (.atom a)) ∈ T.label q.val →
      a.relation = .ge ∧ Formula.IsSubformula (.atom a) φ) :
    ∃ e : T.TableauExecution h σ.horizon σ, e.goal := by
  obtain ⟨p,run,acc,sat⟩ := recognized
  obtain ⟨s⟩ := T.path_schedule σ P hf p run acc (sat _)
  classical
  let sample (i : Fin P.size) (u : Set.Icc (0 : ℝ) (STLTableau.Judgement.duration P i)) :
      Var → ℝ :=
    if hu : u.val < STLTableau.Judgement.duration P i then
      σ.value (pieceTime σ P i ⟨u.val,u.property.1,hu⟩)
    else σ.value (flowSample σ P i)
  have entry (i : Fin P.size) : sample i ⟨0,by simp⟩ = σ.value (pieceEntry σ P i) := by
    unfold sample
    split
    · congr 1
      exact Subtype.ext (by change (P.interval i).left + 0 = (P.interval i).left; ring)
    · rename_i hz
      by_cases hc : (P.interval i).rightBoundary.Includes
      · apply congrArg σ.value
        apply Subtype.ext
        rw [flowSample_owned σ P i hc]
        change ¬ 0 < (P.interval i).right - (P.interval i).left at hz
        change (P.interval i).right = (P.interval i).left
        linarith [P.left_le_right i]
      · simp [flowSample,hc]
  have observed (i : Fin P.size) (u : Set.Icc (0 : ℝ) (STLTableau.Judgement.duration P i))
      (hu : u.val < STLTableau.Judgement.duration P i) :
      sample i u = σ.value (pieceTime σ P i ⟨u.val,u.property.1,hu⟩) := dif_pos hu
  have safe (i : Fin s.n) (u : Set.Icc (0 : ℝ)
      (STLTableau.Judgement.duration P ⟨i.val,i.isLt.trans_le s.count⟩)) a
      (ha : Local.predicate (.plain (.atom a)) ∈ T.label (s.q i).val) :
      a.Holds (sample ⟨i.val,i.isLt.trans_le s.count⟩ u) := by
    let j : Fin P.size := ⟨i.val,i.isLt.trans_le s.count⟩
    have atoms := T.piece_entry_atoms σ φ hw P j (s.q i) _ (s.labels i) (input _)
    by_cases zero : u.val = 0
    · have same : u = ⟨0,by simp⟩ := Subtype.ext zero
      rw [same,entry]
      exact atoms _ ha
    have holds := s.labels i _ ha
    simp only [Local.holds,Local.toJudgement,Section3.Judgement.holds,
      dif_pos (show i.val < P.size from j.isLt),
      Predicate.holds,predicateSatisfies,FiniteSignal.Satisfies] at holds
    by_cases hu : u.val < STLTableau.Judgement.duration P j
    · rw [observed j u hu]
      apply holds
      change (P.interval j).left + u.val ∈ P.interval j
      have positive : 0 < u.val := lt_of_le_of_ne u.property.1 (Ne.symm zero)
      exact ⟨Or.inl (by linarith),Or.inl (by
        change u.val < (P.interval j).right - (P.interval j).left at hu
        linarith)⟩
    · rw [show sample j u = σ.value (flowSample σ P j) from dif_neg hu]
      by_cases hc : (P.interval j).rightBoundary.Includes
      · apply holds
        rw [flowSample_owned σ P j hc]
        exact (P.interval j).right_mem (P.nonempty j) hc
      · simpa only [flowSample,dif_neg hc] using atoms _ ha
  obtain ⟨e,goal,_⟩ := T.build_execution h σ P s sample entry observed safe
  exact ⟨e,goal⟩

/-- Apply the clock schedule to slices of a single full system execution.
The system and property use the same physical values even at the closed
flow endpoints. No marker coordinate is added to the product. -/
private theorem build_over_system {Mode Label : Type*} {H : HybridAutomaton Mode Label Var}
    (sys : H.PrelimExecution σ) (full : sys.ReachesHorizon)
    (direct : sys.initialState = sys.start ⟨0,sys.nonempty⟩)
    (single : ∀ (k : Fin sys.count) (live : k.val+1 < sys.count),
      H.DiscreteStep (sys.finish k) (sys.start ⟨k.val+1,live⟩))
    (flows : H.ContinuousFlows) (canonical : CanonicalBoundaryForms σ P)
    (s : Schedule T σ P)
    (owner : ∀ (i : Fin s.n),
      let J := P.interval ⟨i.val,i.isLt.trans_le s.count⟩
      ∃ k : Fin sys.count, sys.boundary k.castSucc ≤ J.left ∧
        J.left < sys.boundary k.succ ∧ J.right ≤ sys.boundary k.succ)
    (input : ∀ (q : T.states) a, Local.predicate (.plain (.atom a)) ∈ T.label q.val →
      a.relation = .ge ∧ Continuous a.function) :
    ∃ e : T.CanonicalExecution h σ.horizon σ, e.goal ∧
      Nonempty (CanonicalSynchronization H h σ.horizon e) := by
  classical
  have bounded (i : Fin P.size) (live : i.val < s.n) :
      ∃ k : Fin sys.count, sys.boundary k.castSucc ≤ (P.interval i).left ∧
        (P.interval i).left < sys.boundary k.succ ∧ (P.interval i).right ≤ sys.boundary k.succ :=
    owner ⟨i.val,live⟩
  choose k kb using bounded
  let fallback (i : Fin P.size) (u : Set.Icc (0 : ℝ) (STLTableau.Judgement.duration P i)) :
      Var → ℝ :=
    if hu : u.val < STLTableau.Judgement.duration P i then
      σ.value (pieceTime σ P i ⟨u.val,u.property.1,hu⟩)
    else σ.value (pieceEntry σ P i)
  let sampleAt (i : Fin P.size) (live : i.val < s.n)
      (u : Set.Icc (0 : ℝ) (STLTableau.Judgement.duration P i)) : Var → ℝ :=
    sys.curve (k i live) ⟨(P.interval i).left - sys.boundary (k i live).castSucc + u.val, by
      have h := kb i live
      have hd : (sys.duration (k i live) : ℝ) =
        sys.boundary (k i live).succ - sys.boundary (k i live).castSucc := sys.duration_eq _
      have up : u.val ≤ (P.interval i).right - (P.interval i).left := u.property.2
      constructor <;> linarith [h.1,h.2.2,u.property.1]⟩
  let sample (i : Fin P.size) (u : Set.Icc (0 : ℝ) (STLTableau.Judgement.duration P i)) :
      Var → ℝ :=
    if live : i.val < s.n then sampleAt i live u else fallback i u
  have observeAt (i : Fin P.size) (live : i.val < s.n)
      (u : Set.Icc (0 : ℝ) (STLTableau.Judgement.duration P i))
      (t : σ.Time) (eq : t.val = (P.interval i).left + u.val)
      (inside : t.val < sys.boundary (k i live).succ) : sampleAt i live u = σ.value t := by
    have low : sys.boundary (k i live).castSucc ≤ t.val := by
      linarith [(kb i live).1,u.property.1]
    have obs := sys.signal_eq (k i live) t ⟨low,inside⟩
    refine Eq.trans ?_ obs.symm
    apply congrArg (sys.curve (k i live))
    apply Subtype.ext
    change (P.interval i).left - sys.boundary (k i live).castSucc + u.val =
      t.val - sys.boundary (k i live).castSucc
    linarith
  have entry (i : Fin P.size) : sample i ⟨0,by simp⟩ = σ.value (pieceEntry σ P i) := by
    unfold sample
    split_ifs with live
    · exact observeAt i live _ _ (by change (P.interval i).left = _ + 0; ring) (kb i live).2.1
    · unfold fallback
      split
      · congr 1
        exact Subtype.ext (by change (P.interval i).left + 0 = (P.interval i).left; ring)
      · rfl
  have observed (i : Fin P.size) (u : Set.Icc (0 : ℝ) (STLTableau.Judgement.duration P i))
      (hu : u.val < STLTableau.Judgement.duration P i) :
      sample i u = σ.value (pieceTime σ P i ⟨u.val,u.property.1,hu⟩) := by
    unfold sample
    split_ifs with live
    · apply observeAt i live _ _ rfl
      change (P.interval i).left + u.val < _
      have hd : (STLTableau.Judgement.duration P i : ℝ) =
        (P.interval i).right - (P.interval i).left := rfl
      linarith [(kb i live).2.2]
    · exact dif_pos hu
  have safe (i : Fin s.n) (u : Set.Icc (0 : ℝ)
      (STLTableau.Judgement.duration P ⟨i.val,i.isLt.trans_le s.count⟩)) a
      (ha : Local.predicate (.plain (.atom a)) ∈ T.label (s.q i).val) :
      a.Holds (sample ⟨i.val,i.isLt.trans_le s.count⟩ u) := by
    let j : Fin P.size := ⟨i.val,i.isLt.trans_le s.count⟩
    have atom (t : σ.Time) (ht : t.val ∈ P.interval j) : a.Holds (σ.value t) := by
      have hh := s.labels i _ ha
      simp only [Local.holds,Local.toJudgement,Section3.Judgement.holds,
        dif_pos (show i.val < P.size from j.isLt),Predicate.holds,predicateSatisfies,FiniteSignal.Satisfies] at hh
      exact hh t ht
    by_cases hp : 0 < (STLTableau.Judgement.duration P j : ℝ)
    · have continuous : Continuous (sample j) := by
        simp only [sample,dif_pos (show j.val < s.n from i.isLt)]
        change Continuous (fun v => sys.curve (k j i.isLt) _)
        exact (flows _ (sys.continuousStep (k j i.isLt)).evolves).comp
          ((continuous_const.add continuous_subtype_val).subtype_mk _)
      apply atom_on_closed_curve_of_interior (sample j) hp continuous a (input _ a ha).1 (input _ a ha).2 _ u
      intro v pos before
      rw [observed j v before]
      apply atom
      change (P.interval j).left + v.val ∈ P.interval j
      have hh : (STLTableau.Judgement.duration P j : ℝ) = (P.interval j).right - (P.interval j).left := rfl
      exact ⟨Or.inl (by linarith),Or.inl (by linarith)⟩
    · have zero : (STLTableau.Judgement.duration P j : ℝ) = 0 :=
        le_antisymm (le_of_not_gt hp) (STLTableau.Judgement.duration P j).coe_nonneg
      have uz : u = ⟨0,by simp⟩ := Subtype.ext (by linarith [u.property.1,u.property.2])
      rw [uz,entry]
      apply atom
      change (P.interval j).left ∈ P.interval j
      have eql : (P.interval j).right = (P.interval j).left := by
        change (P.interval j).right - (P.interval j).left = 0 at zero
        linarith
      rw [← MarkedInterval.mem_carrier, P.carrier_eq_singleton_of_endpoints_eq j eql]
      exact Set.mem_singleton _
  obtain ⟨raw,goal,countN,count,bounds,curve,compatible⟩ :=
    T.build_execution h σ P s sample entry observed safe
  let e : T.CanonicalExecution h σ.horizon σ := ⟨raw,compatible canonical⟩
  let j (i : Fin e.n) : Fin P.size := ⟨i.val,i.isLt.trans_le count⟩
  have nEq : e.n = s.n := countN
  refine ⟨e,goal,⟨{
    system := sys
    full := full
    direct := direct
    owner := fun i => k (j i) (nEq ▸ i.isLt)
    bounds := ?_
    singleJump := single
    shared := ?_ }⟩⟩
  · intro i
    have hb := kb (j i) (nEq ▸ i.isLt)
    exact ⟨hb.1.trans_eq (bounds i).1, (bounds i).1.symm.trans_lt hb.2.1,
      (bounds i).2.symm.le.trans hb.2.2⟩
  · intro i u x
    obtain ⟨v,hv,hx⟩ := curve i u x
    let live : (j i).val < s.n := nEq ▸ i.isLt
    let z : Set.Icc (0 : ℝ) (sys.duration (k (j i) live)) :=
      ⟨(P.interval (j i)).left - sys.boundary (k (j i) live).castSucc + v.val, by
        have hh := kb (j i) live
        have hd : (sys.duration (k (j i) live) : ℝ) =
            sys.boundary (k (j i) live).succ - sys.boundary (k (j i) live).castSucc := sys.duration_eq _
        have up : v.val ≤ (P.interval (j i)).right - (P.interval (j i)).left := v.property.2
        constructor <;> linarith [hh.1,hh.2.2,v.property.1]⟩
    refine ⟨z,by change (P.interval (j i)).left - _ + v.val = _; rw [bounds i |>.1,hv],?_⟩
    have live' : i.val < s.n := live
    simpa only [sample,dif_pos live',sampleAt] using hx

/-- The forward path construction for the composed automaton. The original
partition refines the actual system flows through the goal. -/
theorem canonical_forward_with_system {Mode Label : Type*} {H : HybridAutomaton Mode Label Var}
    (sys : H.PrelimExecution σ) (full : sys.ReachesHorizon)
    (direct : sys.initialState = sys.start ⟨0,sys.nonempty⟩)
    (single : ∀ (k : Fin sys.count) (live : k.val+1 < sys.count),
      H.DiscreteStep (sys.finish k) (sys.start ⟨k.val+1,live⟩))
    (flows : H.ContinuousFlows) (fine : P.FinerThan (sys.fullFlowPartition full))
    (canonical : CanonicalBoundaryForms σ P) (hf : ∀ q, (T.label q).Finite)
    (recognized : T.recognizes hf σ P)
    (input : ∀ (q : T.states) a, Local.predicate (.plain (.atom a)) ∈ T.label q.val →
      a.relation = .ge ∧ Continuous a.function) :
    ∃ e : T.CanonicalExecution h σ.horizon σ, e.goal ∧
      Nonempty (CanonicalSynchronization H h σ.horizon e) := by
  obtain ⟨p,run,acc,sat⟩ := recognized
  have owner (i : Fin P.size) : ∃ k : Fin sys.count,
      sys.boundary k.castSucc ≤ (P.interval i).left ∧
      (P.interval i).left < sys.boundary k.succ ∧ (P.interval i).right ≤ sys.boundary k.succ :=
    ⟨sys.cellOwner full P fine i,(sys.cell_bounds full P fine i).1,
      sys.cell_entry_lt full P fine i,(sys.cell_bounds full P fine i).2.2⟩
  obtain ⟨s⟩ := T.path_schedule σ P hf p run acc (sat _)
  exact T.build_over_system h σ P sys full direct single flows canonical s
    (fun i => owner ⟨i.val,i.isLt.trans_le s.count⟩) input

end Tableau

end STLTableau.Section4
