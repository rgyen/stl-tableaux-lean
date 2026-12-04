import STLTableaux.Finiteness.Derivation.Selection.SelectedPathOrigins
import STLTableaux.Finiteness.Derivation.Branches.RawBranchUpperShape

/-! Traces the left clock of each clocked branch to the input or to a timed
opening in the same derivation. -/
namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock]

def ClockedLeft (p : Predicate Clock Var) (c : Clock)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) : Prop :=
  (∃m,p=.upper c m kind I φ) ∨ (∃d m r,p=.bounded c d m r kind I φ)

def incomingClockedLeft (L : List (Local Clock Var)) (c : Clock)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) : Prop :=
  ∃p,Local.predicate p∈L ∧ClockedLeft p c kind I φ

def ledgerOpeningLeft (L : List (RawLedgerEntry (Clock := Clock) (Var := Var)))
    (c : Clock) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) : Prop :=
  ∃e∈L,∃m,e.source=.plain (timedFormula kind I φ) ∧
    Predicate.upper c m kind I φ∈e.body.currentPredicates

theorem ledgerOpeningLeft.cons {L : List (RawLedgerEntry (Clock := Clock) (Var := Var))}
    (a : RawLedgerEntry (Clock := Clock) (Var := Var))
    {c : Clock} {kind : TemporalKind} {I : TimeInterval} {φ : Formula Var}
    (h : ledgerOpeningLeft L c kind I φ) : ledgerOpeningLeft (a::L) c kind I φ := by
  obtain ⟨e,he,m,hs,hp⟩ := h
  exact ⟨e,List.mem_cons_of_mem _ he,m,hs,hp⟩

private theorem ordinary_left
    {E : Set (Predicate Clock Var)} {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    (owned : OwnedPending J R W) (choice : OrdinaryChoice E owned)
    (c : Clock) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (h : incomingClockedLeft choice.child.locals c kind I φ) :
    incomingClockedLeft owned.locals c kind I φ ∨
      ledgerOpeningLeft [⟨choice.p,choice.B,choice.branch⟩] c kind I φ := by
  obtain ⟨q,hq,hqLeft⟩ := h
  rcases (ordinary_child_current owned choice q).1 hq with hnew | hold
  · rcases hqLeft with ⟨m,rfl⟩ | ⟨d,m,r,rfl⟩
    · have ho := choice.branch.current_upper_opening c m kind I φ hnew
      exact Or.inr ⟨⟨choice.p,choice.B,choice.branch⟩,by simp,m,ho.1,hnew⟩
    · exact False.elim (choice.branch.no_current_bounded c d m r kind I φ hnew)
  · exact Or.inl ⟨q,ordinary_rest_subset owned choice hold,hqLeft⟩

private theorem boundary_left
    {E : Set (Predicate Clock Var)} {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    (owned : OwnedPending J R W) {required : Bool} (choice : BoundaryChoice E owned required)
    (c : Clock) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (h : incomingClockedLeft choice.child.locals c kind I φ) :
    incomingClockedLeft owned.locals c kind I φ := by
  obtain ⟨q,hq,hqLeft⟩ := h
  rcases (boundary_child_current owned choice q).1 hq with hupper | hold
  · subst q
    rcases hqLeft with ⟨m,he⟩ | ⟨d,m,r,he⟩
    · have heq := Predicate.upper.inj he
      rcases heq with ⟨hc,_,hk,hI,hφ⟩
      subst c; subst kind; subst I; subst φ
      refine ⟨.bounded choice.c choice.d choice.m (Marker.complement choice.ell) choice.kind choice.I choice.phi,?_,Or.inr ?_⟩
      · rw [choice.split]; simp
      · exact ⟨choice.d,choice.m,Marker.complement choice.ell,rfl⟩
    · cases he
  · exact ⟨q,boundary_rest_subset owned choice hold,hqLeft⟩

/-- Every actual clocked ledger event has either an incoming left owner or an
actual timed opening in this SAME selected ledger, preserving the full family. -/
theorem SelectedTree.clocked_ledger_left_origin
    {E : Set (Predicate Clock Var)} {U : Set Clock}
    {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    {owned : OwnedPending J R W} {H Er : MixedJ Clock Var}
    (T : SelectedTree E U owned H Er)
    (e : RawLedgerEntry (Clock := Clock) (Var := Var)) (he : e∈T.rawLedger)
    (c : Clock) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (hc : ClockedLeft e.source c kind I φ) :
    incomingClockedLeft owned.locals c kind I φ ∨ ledgerOpeningLeft T.rawLedger c kind I φ := by
  induction T with
  | zero => cases he
  | ordinary owned choice tail ih =>
    rcases List.mem_cons.mp he with rfl | ht
    · exact Or.inl ⟨choice.p,by rw [choice.split];simp,hc⟩
    · rcases ih ht with hold | hopen
      · rcases ordinary_left owned choice c kind I φ hold with hold | hopen
        · exact Or.inl hold
        · obtain ⟨a,ha,m,hs,hp⟩ := hopen
          have heq : a=⟨choice.p,choice.B,choice.branch⟩ := by simpa using ha
          subst a
          exact Or.inr ⟨_,by simp [SelectedTree.rawLedger],m,hs,hp⟩
      · exact Or.inr (ledgerOpeningLeft.cons _ hopen)
  | required owned choice tail ih =>
    rcases ih he with hold | hopen
    · exact Or.inl (boundary_left owned choice c kind I φ hold)
    · exact Or.inr hopen
  | optional owned choice upper forced tail ih =>
    rcases List.mem_cons.mp he with rfl | ht
    · exact Or.inl (boundary_left owned choice c kind I φ ⟨upper.p,by rw [upper.split];simp,hc⟩)
    · rcases ih ht with hold | hopen
      · rcases ordinary_left choice.child upper c kind I φ hold with hold | hopen
        · exact Or.inl (boundary_left owned choice c kind I φ hold)
        · obtain ⟨a,ha,m,hs,hp⟩ := hopen
          have heq : a=⟨upper.p,upper.B,upper.branch⟩ := by simpa using ha
          subst a
          exact Or.inr ⟨_,by simp [SelectedTree.rawLedger],m,hs,hp⟩
      · exact Or.inr (ledgerOpeningLeft.cons _ hopen)

end STLTableau.Section4.Finiteness
