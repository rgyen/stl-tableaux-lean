/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.ModelChecking.Reduction.RawCanonicalModelChecking
/-!
# Ordinary finite product reachability does not extract a canonical observation

The actual raw finite tableau for `(x ≥ 0 U -x ≥ 0) ∧ (true U x-1 ≥ 0)`
can reach a goal in an ordinary product prefix, although the projected full
system signal never satisfies `-x ≥ 0`. The monitor tests the pre-jump value
in a zero-duration visit; Section 2 observes the post-jump value instead.

The system starts with a positive flow, has no consecutive discrete steps,
and also supplies a longer full signal. This is a counterexample to the
finite reachability-to-observation bridge, not to full product trajectory
membership or the robust model-checking margin theorem.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
noncomputable section
namespace CanonicalProductObservationCounterexample
open STLTableau STLTableau.Section3 STLTableau.Section4 STLTableau.Section4.Finiteness

inductive CExpr where
  | pred : Formula Unit → CExpr
  | next : Formula Unit → CExpr
  | conj : CExpr → CExpr → CExpr

def CExpr.syntax : CExpr → Section3.Judgement Nat Unit
  | .pred φ => .predicate (.plain φ)
  | .next φ => .next (.predicate (.plain φ))
  | .conj J K => .conj J.syntax K.syntax

def CExpr.form : CExpr → Section3.TransitionForm Nat Unit
  | .pred φ => .ofState (.ofLocal (.predicate (.plain φ)))
  | .next φ => .ofNextState (.ofLocal (.predicate (.plain φ)))
  | .conj J K => J.form.union K.form

theorem CExpr.no_resets (J : CExpr) :
    J.form.current.resets = ClockResetSet.empty ∧
    ∀ N, J.form.nextPart = some N → N.resets = ClockResetSet.empty := by
  induction J with
  | pred φ => exact ⟨rfl,by intro N hn; cases hn⟩
  | next φ => exact ⟨rfl,by intro N hn; cases hn; rfl⟩
  | conj J K ihJ ihK =>
    constructor
    · change J.form.current.resets.union K.form.current.resets = _
      rw [ihJ.1,ihK.1]
      rfl
    · intro N hn
      change Section3.TransitionForm.unionNext J.form.nextPart K.form.nextPart = some N at hn
      cases hj : J.form.nextPart with
      | none =>
        simp only [hj,Section3.TransitionForm.unionNext] at hn
        exact ihK.2 N hn
      | some A =>
        cases hk : K.form.nextPart with
        | none =>
          simp only [hj,hk,Section3.TransitionForm.unionNext,Option.some.injEq] at hn
          subst N
          exact ihJ.2 A hj
        | some B =>
          simp only [hj,hk,Section3.TransitionForm.unionNext,Option.some.injEq] at hn
          subst N
          change A.resets.union B.resets = _
          rw [ihJ.2 A hj,ihK.2 B hk]
          rfl

theorem CExpr.bound_empty (J : CExpr) : J.form.boundClocks = ∅ := by
  unfold Section3.TransitionForm.boundClocks
  rw [J.no_resets.1]
  have emptyClocks : (ClockResetSet.empty : ClockResetSet Nat).clocks = ∅ := by
    ext c
    constructor
    · rintro ⟨a,ha⟩
      cases ha
    · intro hc
      exact hc.elim
  rw [emptyClocks]
  cases hn : J.form.nextPart with
  | none => exact Set.union_empty _
  | some N =>
    change ∅ ∪ N.resets.clocks = ∅
    rw [J.no_resets.2 N hn,emptyClocks]
    exact Set.union_empty _

theorem CExpr.safe (J : CExpr) : SafeNormalization J.syntax J.form := by
  induction J with
  | pred φ => exact .predicate _
  | next φ => exact .next (.predicate _) rfl
  | conj J K hJ hK =>
    apply SafeNormalization.conj hJ hK
    apply Section3.TransitionForm.unionCompatible_of_boundFresh <;> simp [CExpr.bound_empty]

open CompletedDerivation

def leftAtom : AtomicProposition Unit := ⟨1,fun _ => (),fun v => v 0,.ge⟩
def witnessAtom : AtomicProposition Unit := ⟨1,fun _ => (),fun v => -v 0,.ge⟩
def laterAtom : AtomicProposition Unit := ⟨1,fun _ => (),fun v => v 0 - 1,.ge⟩
def leftF : Formula Unit := .atom leftAtom
def witnessF : Formula Unit := .atom witnessAtom
def laterF : Formula Unit := .atom laterAtom
def firstU : Formula Unit := Formula.untimedUntil leftF witnessF
def secondU : Formula Unit := Formula.untimedUntil .truth laterF
def rootF : Formula Unit := .and firstU secondU

def cont (φ ψ : Formula Unit) : CExpr := .conj (.pred φ) (.next (Formula.untimedUntil φ ψ))
def term (φ ψ : Formula Unit) : CExpr := .conj (.pred φ) (.pred ψ)

def until_cont (φ ψ : Formula Unit)
    (ha : (Predicate.plain φ : Predicate Nat Unit).IsAtomic) :
    Tree (CExpr.pred (Formula.untimedUntil φ ψ)).syntax
      (CExpr.conj (.pred (Formula.untimedUntil φ ψ)) (cont φ ψ)).syntax
      (cont φ ψ).syntax := by
  refine .expandSolo (.finite (.plainUntil φ ψ)
    (B := .conj (.predicate (.plain φ)) (.next (.predicate (.plain (Formula.untimedUntil φ ψ)))))
    ?_) ?_ ?_ (.conj (.leaf (.atomic _ ha)) (.leaf (.next _)))
  · simp [ExpansionRule.plainUntil]
  · simp [Predicate.IsAtomic,Formula.untimedUntil]
  · simp [FreshWithoutContext,resetNames,Section3.Judgement.ofFinite]

def until_term (φ ψ : Formula Unit)
    (ha : (Predicate.plain φ : Predicate Nat Unit).IsAtomic)
    (hb : (Predicate.plain ψ : Predicate Nat Unit).IsAtomic) :
    Tree (CExpr.pred (Formula.untimedUntil φ ψ)).syntax
      (CExpr.conj (.pred (Formula.untimedUntil φ ψ)) (term φ ψ)).syntax
      (term φ ψ).syntax := by
  refine .expandSolo (.finite (.plainUntil φ ψ)
    (B := .conj (.predicate (.plain φ)) (.predicate (.plain ψ)))
    ?_) ?_ ?_ (.conj (.leaf (.atomic _ ha)) (.leaf (.atomic _ hb)))
  · simp [ExpansionRule.plainUntil]
  · simp [Predicate.IsAtomic,Formula.untimedUntil]
  · simp [FreshWithoutContext,resetNames,Section3.Judgement.ofFinite]

def H0 : CExpr := .conj (.pred rootF)
  (.conj (.conj (.pred firstU) (cont leftF witnessF))
    (.conj (.pred secondU) (cont .truth laterF)))
def A0 : CExpr := .conj (cont leftF witnessF) (cont .truth laterF)
def J1 : CExpr := .conj (.pred firstU) (.pred secondU)
def H1 : CExpr := .conj (.conj (.pred firstU) (term leftF witnessF))
  (.conj (.pred secondU) (cont .truth laterF))
def A1 : CExpr := .conj (term leftF witnessF) (cont .truth laterF)
def H2 : CExpr := .conj (.pred secondU) (term .truth laterF)
def A2 : CExpr := term .truth laterF

def tree0 : Tree (CExpr.pred rootF).syntax H0.syntax A0.syntax := by
  refine .expandSolo (.finite (.plainAnd firstU secondU)
    (B := .conj (.predicate (.plain firstU)) (.predicate (.plain secondU)))
    ?_) ?_ ?_ (.conj (until_cont leftF witnessF trivial) (until_cont .truth laterF trivial))
  · simp [ExpansionRule.plainAnd]
  · simp [Predicate.IsAtomic,rootF]
  · simp [FreshWithoutContext,resetNames,Section3.Judgement.ofFinite]

def tree1 : Tree J1.syntax H1.syntax A1.syntax :=
  .conj (until_term leftF witnessF trivial trivial) (until_cont .truth laterF trivial)
def tree2 : Tree (CExpr.pred secondU).syntax H2.syntax A2.syntax :=
  until_term .truth laterF trivial trivial


private theorem reset_ext {R S : ClockResetSet Nat} (eq : R.value = S.value) : R = S := by
  cases R; cases S; cases eq; rfl

private theorem restrict_empty (A : Set Nat) :
    LocalResetSupport.restrictResets ClockResetSet.empty A = ClockResetSet.empty := by
  classical
  apply reset_ext
  funext c
  change (if c ∈ A then (none : Option NNReal) else none) = none
  split_ifs <;> rfl

private theorem trim_state_no_reset (S : Section3.StateForm Nat Unit)
    (eq : S.resets = ClockResetSet.empty) : ResetTrimming.trimState S = S := by
  apply Section3.StateForm.ext_components
    (S := ResetTrimming.trimState S) (T := S)
  · rfl
  · change LocalResetSupport.restrictResets S.resets S.localClocks = S.resets
    rw [eq,restrict_empty]
  · rfl

theorem CExpr.trim_eq (J : CExpr) : ResetTrimming.trim J.form = J.form := by
  have current : (ResetTrimming.trim J.form).current = J.form.current := by
    apply Section3.StateForm.ext_components
      (S := (ResetTrimming.trim J.form).current) (T := J.form.current)
    · rfl
    · change LocalResetSupport.restrictResets J.form.current.resets _ = J.form.current.resets
      rw [J.no_resets.1,restrict_empty]
    · rfl
  have next : J.form.nextPart.map ResetTrimming.trimState = J.form.nextPart := by
    cases hn : J.form.nextPart with
    | none => rfl
    | some N => exact congrArg some (trim_state_no_reset N (J.no_resets.2 N hn))
  exact congrArg₂ Section3.TransitionForm.mk current next

private theorem projection0 : H0.form.atomicProjection = A0.form := by
  apply congrArg₂ Section3.TransitionForm.mk ?_ (by rfl)
  apply Section3.StateForm.ext_components
    (S := H0.form.atomicProjection.current) (T := A0.form.current)
  · simp [H0,A0,CExpr.form,cont,Section3.TransitionForm.union,Section3.TransitionForm.ofState,
      Section3.TransitionForm.ofNextState,Section3.StateForm.union,Section3.StateForm.ofLocal,
      Section3.StateForm.empty,Section3.TransitionForm.atomicProjection,Section3.TransitionForm.restrictCurrent]
  · rfl
  · ext l
    cases l <;> simp [H0,A0,CExpr.form,cont,Section3.TransitionForm.union,
      Section3.TransitionForm.ofState,Section3.TransitionForm.ofNextState,
      Section3.StateForm.union,Section3.StateForm.ofLocal,Section3.StateForm.empty,
      Section3.TransitionForm.atomicProjection,Section3.TransitionForm.restrictCurrent,
      Section3.TransitionForm.KeepAtomic,Predicate.IsAtomic,or_and_right,and_or_left,rootF,firstU,secondU,
      leftF,witnessF,laterF,Formula.untimedUntil]
    all_goals
      rename_i p
      cases p <;> simp_all
      rename_i φ
      cases φ <;> simp_all

private theorem projection1 : H1.form.atomicProjection = A1.form := by
  apply congrArg₂ Section3.TransitionForm.mk ?_ (by rfl)
  apply Section3.StateForm.ext_components
    (S := H1.form.atomicProjection.current) (T := A1.form.current)
  · simp [H1,A1,CExpr.form,cont,term,Section3.TransitionForm.union,Section3.TransitionForm.ofState,
      Section3.TransitionForm.ofNextState,Section3.StateForm.union,Section3.StateForm.ofLocal,
      Section3.StateForm.empty,Section3.TransitionForm.atomicProjection,Section3.TransitionForm.restrictCurrent]
  · rfl
  · ext l
    cases l <;> simp [H1,A1,CExpr.form,cont,term,Section3.TransitionForm.union,
      Section3.TransitionForm.ofState,Section3.TransitionForm.ofNextState,
      Section3.StateForm.union,Section3.StateForm.ofLocal,Section3.StateForm.empty,
      Section3.TransitionForm.atomicProjection,Section3.TransitionForm.restrictCurrent,
      Section3.TransitionForm.KeepAtomic,Predicate.IsAtomic,or_and_right,and_or_left,firstU,secondU,
      leftF,witnessF,laterF,Formula.untimedUntil]
    all_goals
      rename_i p
      cases p <;> simp_all
      rename_i φ
      cases φ <;> simp_all

private theorem projection2 : H2.form.atomicProjection = A2.form := by
  apply congrArg₂ Section3.TransitionForm.mk ?_ (by rfl)
  apply Section3.StateForm.ext_components
    (S := H2.form.atomicProjection.current) (T := A2.form.current)
  · simp [H2,A2,CExpr.form,term,Section3.TransitionForm.union,Section3.TransitionForm.ofState,
      Section3.StateForm.union,Section3.StateForm.ofLocal,Section3.TransitionForm.atomicProjection,
      Section3.TransitionForm.restrictCurrent]
  · rfl
  · ext l
    cases l <;> simp [H2,A2,CExpr.form,term,Section3.TransitionForm.union,
      Section3.TransitionForm.ofState,Section3.StateForm.union,Section3.StateForm.ofLocal,
      Section3.TransitionForm.atomicProjection,Section3.TransitionForm.restrictCurrent,
      Section3.TransitionForm.KeepAtomic,Predicate.IsAtomic,or_and_right,and_or_left,secondU,laterF,Formula.untimedUntil]
    all_goals
      rename_i p
      cases p <;> simp_all
      rename_i φ
      cases φ <;> simp_all

theorem admitted0 : RawCompletedDerivation.Admitted
    (CExpr.pred rootF).form.current H0.form := by
  apply RawCompletedDerivation.Admitted.replayed (M₀ := (CExpr.pred rootF).form.current) rfl
    (RawCompletedDerivation.Member.completed tree0 (.predicate _) H0.safe ?_) H0.trim_eq
  rw [projection0]
  exact A0.safe

theorem admitted1 : RawCompletedDerivation.Admitted J1.form.current H1.form := by
  apply RawCompletedDerivation.Admitted.replayed (M₀ := J1.form.current) rfl
    (RawCompletedDerivation.Member.completed tree1 J1.safe H1.safe ?_) H1.trim_eq
  rw [projection1]
  exact A1.safe

theorem admitted2 : RawCompletedDerivation.Admitted
    (CExpr.pred secondU).form.current H2.form := by
  apply RawCompletedDerivation.Admitted.replayed (M₀ := (CExpr.pred secondU).form.current) rfl
    (RawCompletedDerivation.Member.completed tree2 (.predicate _) H2.safe ?_) H2.trim_eq
  rw [projection2]
  exact A2.safe


def allC : CExpr := .conj (.pred rootF) (.conj (.pred firstU) (.conj (.pred secondU)
  (.conj (.pred leftF) (.conj (.pred witnessF) (.conj (.pred .truth) (.pred laterF))))))

theorem CExpr.guards_empty (J : CExpr) : J.form.current.guards = ∅ := by
  induction J with
  | pred φ => rfl
  | next φ => rfl
  | conj J K hJ hK =>
    change J.form.current.guards ∪ K.form.current.guards = ∅
    rw [hJ,hK,Set.union_empty]

theorem CExpr.subsumed_of_locals (J K : CExpr) (next : J.form.nextPart = none)
    (locals : J.form.current.locals ⊆ K.form.current.locals) :
    SyntacticallySubsumed J.form K.form := by
  refine ⟨⟨?_,?_,locals⟩,?_,?_⟩
  · rw [J.guards_empty]
    exact Set.empty_subset _
  · intro c a hc
    rw [J.no_resets.1] at hc
    cases hc
  · apply Set.disjoint_left.mpr
    rintro c ⟨a,ha⟩ _
    rw [K.no_resets.1] at ha
    cases ha
  · intro N hn
    rw [next] at hn
    cases hn

private theorem source_nonatomic {p : Predicate Nat Unit} {Λ B}
    (branch : ConcreteMixed.catalogue.Branch p Λ B) : ¬ p.IsAtomic := by
  rcases branch with finite | infinite | opening
  · obtain ⟨p₀,R,J,F,rfl,hr,hm,_,_⟩ := finite
    exact (RawBranch.finite hr hm).source_nonatomic
  · obtain ⟨p₀,R,J,F,rfl,hr,hm,_,_⟩ := infinite
    exact (RawBranch.infinite hr hm).source_nonatomic
  · obtain ⟨c,m,kind,a,φ,F,rfl,_,_⟩ := opening
    exact (RawBranch.opening c m kind a φ).source_nonatomic

private theorem atomic_closed (p : Predicate Nat Unit) (atomic : p.IsAtomic)
    (F : Section3.TransitionForm Nat Unit) : ConcreteMixed.catalogue.RuleClosedFor F p :=
  Or.inl (by rintro ⟨B,hB⟩; exact source_nonatomic hB atomic)

private theorem witnessed_closed (p : Predicate Nat Unit) (J : CExpr)
    (branch : RawBranch p J.syntax) (next : J.form.nextPart = none)
    (locals : J.form.current.locals ⊆ allC.form.current.locals) :
    ConcreteMixed.catalogue.RuleClosedFor allC.form p := by
  have hb := RawClosure.raw_catalogue_branch branch J.safe.normalizes ClockResetSet.empty
  rw [ConcreteContextual.underReset_empty_branchwise] at hb
  rw [← allC.no_resets.1] at hb
  exact Or.inr ⟨J.form,hb,J.subsumed_of_locals allC next locals⟩

private theorem all_closed : ConcreteMixed.catalogue.IsClosed allC.form := by
  intro p hp
  simp only [allC,CExpr.form,Section3.TransitionForm.union,Section3.TransitionForm.ofState,
    Section3.StateForm.union,Section3.StateForm.ofLocal,Set.mem_union,
    Set.mem_singleton_iff,Local.predicate.injEq] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply witnessed_closed _ (.conj (.pred firstU) (.pred secondU))
    · exact .finite (.plainAnd firstU secondU)
        (B := .conj (.predicate (.plain firstU)) (.predicate (.plain secondU)))
        (by simp [ExpansionRule.plainAnd])
    · rfl
    · intro l hl
      simp [CExpr.form,allC,Section3.TransitionForm.union,Section3.TransitionForm.ofState,
        Section3.StateForm.union,Section3.StateForm.ofLocal] at *
      tauto
  · apply witnessed_closed _ (term leftF witnessF)
    · exact .finite (.plainUntil leftF witnessF)
        (B := .conj (.predicate (.plain leftF)) (.predicate (.plain witnessF)))
        (by simp [ExpansionRule.plainUntil])
    · rfl
    · intro l hl
      simp [CExpr.form,term,allC,Section3.TransitionForm.union,Section3.TransitionForm.ofState,
        Section3.StateForm.union,Section3.StateForm.ofLocal] at *
      tauto
  · apply witnessed_closed _ (term .truth laterF)
    · exact .finite (.plainUntil .truth laterF)
        (B := .conj (.predicate (.plain .truth)) (.predicate (.plain laterF)))
        (by simp [ExpansionRule.plainUntil])
    · rfl
    · intro l hl
      simp [CExpr.form,term,allC,Section3.TransitionForm.union,Section3.TransitionForm.ofState,
        Section3.StateForm.union,Section3.StateForm.ofLocal] at *
      tauto
  all_goals
    apply atomic_closed
    trivial

private theorem original_of_sub_all (J : CExpr) (hn : J.form.nextPart = none)
    (hl : J.form.current.locals ⊆ allC.form.current.locals) :
    RawPairedTableau.OriginalGenerator J.form.current := by
  obtain ⟨U,hU,_⟩ := ConcreteMixed.catalogue.exists_minimal_closed_extension_below
    (J.subsumed_of_locals allC hn hl) all_closed
  have same : J.form = Section3.TransitionForm.ofState J.form.current :=
    congrArg₂ Section3.TransitionForm.mk rfl hn
  exact ⟨U,same ▸ hU⟩

theorem original0 : RawPairedTableau.OriginalGenerator (CExpr.pred rootF).form.current := by
  apply original_of_sub_all _ rfl
  intro l hl
  simp [CExpr.form,allC,Section3.TransitionForm.union,Section3.TransitionForm.ofState,
    Section3.StateForm.union,Section3.StateForm.ofLocal] at *
  tauto

theorem original1 : RawPairedTableau.OriginalGenerator J1.form.current := by
  apply original_of_sub_all _ rfl
  intro l hl
  simp [CExpr.form,J1,allC,Section3.TransitionForm.union,Section3.TransitionForm.ofState,
    Section3.StateForm.union,Section3.StateForm.ofLocal] at *
  tauto

theorem original2 : RawPairedTableau.OriginalGenerator (CExpr.pred secondU).form.current := by
  apply original_of_sub_all _ rfl
  intro l hl
  simp [CExpr.form,allC,Section3.TransitionForm.union,Section3.TransitionForm.ofState,
    Section3.StateForm.union,Section3.StateForm.ofLocal] at *
  tauto


private theorem all_locals_inventory : allC.form.current.locals ⊆
    (FiniteInventory.locals (rootPlainFormulas rootF) (rootSlotTriples (Clock := Nat) rootF) : Set _) := by
  classical
  intro l hl
  simp only [allC,CExpr.form,Section3.TransitionForm.union,Section3.TransitionForm.ofState,
    Section3.StateForm.union,Section3.StateForm.ofLocal,Set.mem_union,Set.mem_singleton_iff] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨_,?_,rfl⟩
    simp [rootPlainFormulas,rootF,firstU,secondU,leftF,witnessF,laterF,Formula.untimedUntil]

private theorem state_inventory (S : Section3.StateForm Nat Unit)
    (guards : S.guards = ∅) (resets : S.resets = ClockResetSet.empty)
    (locals : S.locals ⊆ allC.form.current.locals) :
    FiniteInventory.Within (FiniteInventory.locals (rootPlainFormulas rootF) (rootSlotTriples rootF))
      (FiniteInventory.guards (rootSlotTriples rootF))
      (FiniteInventory.resets (rootSlotTriples rootF)) S := by
  refine ⟨locals.trans all_locals_inventory,?_,?_⟩
  · rw [guards]; exact Set.empty_subset _
  · intro c a ha
    rw [resets] at ha
    cases ha

macro "below_all" : tactic => `(tactic|
  (intro l hl
   simp [CExpr.form,H0,H1,H2,A0,A1,A2,J1,cont,term,allC,
     Section3.TransitionForm.union,Section3.TransitionForm.ofState,
     Section3.TransitionForm.ofNextState,Section3.StateForm.empty,
     Section3.StateForm.union,Section3.StateForm.ofLocal] at *
   tauto))

private theorem current_inventory (J : CExpr)
    (hl : J.form.current.locals ⊆ allC.form.current.locals) :
    FiniteInventory.Within (FiniteInventory.locals (rootPlainFormulas rootF) (rootSlotTriples rootF))
      (FiniteInventory.guards (rootSlotTriples rootF))
      (FiniteInventory.resets (rootSlotTriples rootF)) J.form.current :=
  state_inventory _ J.guards_empty J.no_resets.1 hl

theorem inventory0 : H0.form ∈ RawFiniteness.finiteRootInventory rootF := by
  refine ⟨current_inventory H0 (by below_all),?_⟩
  intro N hn
  change some J1.form.current = some N at hn
  cases hn
  exact current_inventory J1 (by below_all)
theorem inventory1 : H1.form ∈ RawFiniteness.finiteRootInventory rootF := by
  refine ⟨current_inventory H1 (by below_all),?_⟩
  intro N hn
  change some (CExpr.pred secondU).form.current = some N at hn
  cases hn
  exact current_inventory (.pred secondU) (by below_all)
theorem inventory2 : H2.form ∈ RawFiniteness.finiteRootInventory rootF := by
  refine ⟨current_inventory H2 (by below_all),?_⟩
  intro N hn
  cases hn

private theorem generator_inventory (J : CExpr)
    (hl : J.form.current.locals ⊆ allC.form.current.locals) :
    Section3.TransitionForm.ofState J.form.current ∈ RawFiniteness.finiteRootInventory rootF :=
  ⟨current_inventory J hl,by intro N hn; cases hn⟩

def s0 : ClosureState Nat Unit := ⟨H0.form,(CExpr.pred rootF).form.current⟩
def s1 : ClosureState Nat Unit := ⟨H1.form,J1.form.current⟩
def s2 : ClosureState Nat Unit := ⟨H2.form,(CExpr.pred secondU).form.current⟩
noncomputable def T := RawFiniteness.finiteTableau (Clock := Nat) (Set.univ : Set Unit) rootF

theorem s0_mem : s0 ∈ T.states :=
  ⟨⟨original0,admitted0⟩,inventory0,generator_inventory (.pred rootF) (by below_all)⟩
theorem s1_mem : s1 ∈ T.states :=
  ⟨⟨original1,admitted1⟩,inventory1,generator_inventory J1 (by below_all)⟩
theorem s2_mem : s2 ∈ T.states :=
  ⟨⟨original2,admitted2⟩,inventory2,generator_inventory (.pred secondU) (by below_all)⟩

theorem initial0 : (s0.incoming,s0) ∈ T.initial :=
  ⟨⟨⟨original0,admitted0⟩,admitted0,rfl⟩,s0_mem⟩
theorem edge01 : (s0,s1.incoming,s1) ∈ T.edges :=
  ⟨⟨⟨original0,admitted0⟩,⟨original1,admitted1⟩,J1.form.current,rfl,admitted1,rfl⟩,
    s0_mem,s1_mem⟩
theorem edge12 : (s1,s2.incoming,s2) ∈ T.edges :=
  ⟨⟨⟨original1,admitted1⟩,⟨original2,admitted2⟩,
    (CExpr.pred secondU).form.current,rfl,admitted2,rfl⟩,s1_mem,s2_mem⟩
theorem final2 : s2 ∈ T.final := ⟨rfl,s2_mem⟩


open HybridAutomaton

def Plant : HybridAutomaton Bool Unit Unit where
  modes_finite := inferInstance
  variables_finite := inferInstance
  edge := {(false,(),true)}
  initial := {s | s.1 = false ∧ s.2 () = 1/2}
  invariant := {s | s.1 = false → 0 ≤ s.2 ()}
  flow := fun s r v => if s.1 = false then v () = s.2 () - r/2 else v () = s.2 ()
  trajectory_closed := HybridFlow.Closed.of_rebase_add _ _
    (by intro q v a b r z first total; cases q <;> dsimp at * <;> push_cast at * <;> linarith)
    (by intro q v a b r z first next; cases q <;> dsimp at * <;> push_cast at * <;> linarith)
  jump := fun _ s s' => s.2 () = 0 ∧ s'.2 () = 2

theorem plant_continuous_flows : Plant.ContinuousFlows := by
  intro q r γ hg
  cases q with
  | false =>
    have same : γ = fun t _ => γ ⟨0,by simp⟩ () - t.val / 2 := by
      funext t x
      cases x
      exact (hg t).1
    rw [same]
    fun_prop
  | true =>
    have same : γ = fun _ => γ ⟨0,by simp⟩ := by
      funext t x
      cases x
      exact (hg t).1
    rw [same]
    exact continuous_const

def plantPoint (q : Bool) (x : ℝ) (valid : q = false → 0 ≤ x) : Plant.State :=
  ⟨(q,fun _ => x),valid⟩
def plantBefore := plantPoint false (1/2) (by intro _; norm_num)
def plantBoundary := plantPoint false 0 (by intro _; norm_num)
def plantAfter := plantPoint true 2 (by intro h; cases h)

theorem plant_jump : Plant.DiscreteStep plantBoundary plantAfter :=
  ⟨⟨(false,(),true),rfl⟩,rfl,rfl,rfl,rfl⟩

theorem plant_step_modes (a b : Plant.State) (step : Plant.DiscreteStep a b) :
    a.val.1 = false ∧ b.val.1 = true := by
  obtain ⟨e,source,target,_⟩ := step
  have edge : e.val = (false,(),true) := e.property
  rw [edge] at source target
  exact ⟨source.symm,target.symm⟩

theorem plant_no_consecutive_zero_time_jumps (a b c : Plant.State) :
    ¬ (Plant.DiscreteStep a b ∧ Plant.DiscreteStep b c) := by
  rintro ⟨first,second⟩
  have t := (plant_step_modes a b first).2
  have f := (plant_step_modes b c second).1
  exact Bool.noConfusion (t.symm.trans f)

def signal (R : ℝ) (positive : 1 < R) : FiniteSignal Unit :=
  ⟨R,by linarith,fun t _ => if t.val < 1 then (1-t.val)/2 else 2⟩
def observed := signal 2 (by norm_num)
def longer := signal 3 (by norm_num)

noncomputable def plantExecution (R : ℝ) (positive : 1 < R) :
    Plant.PrelimExecution (signal R positive) where
  count := 2
  nonempty := by decide
  initialState := plantBefore
  initial_mem := ⟨rfl,rfl⟩
  start := fun i => if i.val = 0 then plantBefore else plantAfter
  finish := fun i => if i.val = 0 then plantBoundary else plantAfter
  boundary := ![0,1,R]
  first_zero := rfl
  increasing := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at * <;> linarith
  last_le_horizon := le_rfl
  duration := fun i => if i.val = 0 then 1 else ⟨R-1,by linarith⟩
  duration_eq := by intro i; fin_cases i <;> simp
                    rfl
  curve := fun i u _ => if i.val = 0 then (1-u.val)/2 else 2
  continuousStep := by
    intro i
    fin_cases i
    · refine ⟨rfl,?_,?_,?_⟩
      · funext x; norm_num [plantBefore,plantPoint]
      · funext x; norm_num [plantBoundary,plantPoint]
      · intro u
        constructor
        · change (1-u.val)/2 = (1:ℝ)/2-u.val/2
          ring
        · change false = false → 0 ≤ (1-u.val)/2
          intro _
          have upper := u.property.2
          change u.val ≤ 1 at upper
          linarith
    · refine ⟨rfl,rfl,rfl,?_⟩
      intro u
      exact ⟨rfl,by intro h; cases h⟩
  initialSteps := .refl
  discreteSteps := by
    intro i hi
    change i.val + 1 < 2 at hi
    have same : i = ⟨0,by decide⟩ := Fin.ext (by change i.val = 0; omega)
    subst i
    exact .single plant_jump
  signal_eq := by
    intro i t ht
    fin_cases i
    · have upper : t.val < 1 := ht.2
      funext x
      change (if t.val < 1 then (1-t.val)/2 else 2) = (1-(t.val-0))/2
      rw [if_pos upper,sub_zero]
    · have lower : 1 ≤ t.val := ht.1
      funext x
      change (if t.val < 1 then (1-t.val)/2 else 2) = 2
      rw [if_neg (not_lt_of_ge lower)]

theorem plant_full (R : ℝ) (positive : 1 < R) :
    (plantExecution R positive).ReachesHorizon := rfl

theorem actual_system_signal : Plant.IsPrelimTrajectory observed :=
  ⟨plantExecution 2 (by norm_num),plant_full _ _⟩
theorem actual_longer_system_signal : Plant.IsPrelimTrajectory longer :=
  ⟨plantExecution 3 (by norm_num),plant_full _ _⟩

theorem input_false : ¬ observed.Satisfies rootF ⟨0,le_rfl,by norm_num [observed,signal]⟩ := by
  intro truth
  obtain ⟨u,_,witness,_⟩ := truth.1
  have positive : 0 < observed.value u () := by
    change 0 < if u.val < 1 then (1-u.val)/2 else 2
    split_ifs with h
    · linarith
    · norm_num
  change 0 ≤ -observed.value u () at witness
  linarith


theorem ready : T.TranslationReady :=
  RawFiniteness.finiteTableau_translationReady Set.univ rootF Set.finite_univ (by simp)
def mode0 : T.states := ⟨s0,s0_mem⟩
def mode1 : T.states := ⟨s1,s1_mem⟩
def mode2 : T.states := ⟨s2,s2_mem⟩
abbrev Monitor := T.canonicalAutomaton ready 2
abbrev Product := T.canonicalProduct Plant ready 2

def monitorValue (t x : ℝ) : T.HAVar → ℝ
  | .inl _ => x
  | .inr _ => t

private theorem atom0 (a : AtomicProposition Unit)
    (ha : Local.predicate (.plain (.atom a)) ∈ T.label s0) : a = leftAtom := by
  change Local.predicate (.plain (.atom a)) ∈ Generated.labels s0 at ha
  simpa [T,Generated.labels,s0,H0,CExpr.form,cont,Section3.TransitionForm.union,
    Section3.TransitionForm.ofState,Section3.TransitionForm.ofNextState,
    Section3.StateForm.union,Section3.StateForm.ofLocal,Section3.StateForm.empty,
    rootF,firstU,secondU,leftF,witnessF,laterF,Formula.untimedUntil,
    Section3.TransitionForm.KeepAtomic,Predicate.IsAtomic] using ha
private theorem atom1 (a : AtomicProposition Unit)
    (ha : Local.predicate (.plain (.atom a)) ∈ T.label s1) :
    a = leftAtom ∨ a = witnessAtom := by
  change Local.predicate (.plain (.atom a)) ∈ Generated.labels s1 at ha
  simpa [T,Generated.labels,s1,H1,CExpr.form,cont,term,Section3.TransitionForm.union,
    Section3.TransitionForm.ofState,Section3.TransitionForm.ofNextState,
    Section3.StateForm.union,Section3.StateForm.ofLocal,Section3.StateForm.empty,
    firstU,secondU,leftF,witnessF,laterF,Formula.untimedUntil,
    Section3.TransitionForm.KeepAtomic,Predicate.IsAtomic,or_comm] using ha
private theorem atom2 (a : AtomicProposition Unit)
    (ha : Local.predicate (.plain (.atom a)) ∈ T.label s2) : a = laterAtom := by
  change Local.predicate (.plain (.atom a)) ∈ Generated.labels s2 at ha
  simpa [T,Generated.labels,s2,H2,CExpr.form,term,Section3.TransitionForm.union,
    Section3.TransitionForm.ofState,Section3.StateForm.union,Section3.StateForm.ofLocal,
    secondU,laterF,Formula.untimedUntil,Section3.TransitionForm.KeepAtomic,Predicate.IsAtomic] using ha

def mon0 (t x : ℝ) (ct : t < 2) (hx : 0 ≤ x) : Monitor.State :=
  ⟨(mode0,monitorValue t x), ⟨by
    intro a ha
    have same := atom0 a ha
    subst a
    exact ⟨fun _ => Set.mem_univ _,hx⟩, ct.le⟩⟩
def mon1 (t : ℝ) (ct : t < 2) : Monitor.State :=
  ⟨(mode1,monitorValue t 0), ⟨by
    intro a ha
    rcases atom1 a ha with rfl | rfl
    · exact ⟨fun _ => Set.mem_univ _,le_rfl⟩
    · exact ⟨fun _ => Set.mem_univ _,by change (0:ℝ) ≤ -0; norm_num⟩, ct.le⟩⟩
def mon2 (t : ℝ) (ct : t < 2) : Monitor.State :=
  ⟨(mode2,monitorValue t 2), ⟨by
    intro a ha
    have same := atom2 a ha
    subst a
    exact ⟨fun _ => Set.mem_univ _,by change (0:ℝ) ≤ 2-1; norm_num⟩,ct.le⟩⟩

private theorem guards_empty (l : EdgeLabel Nat) (empty : l.guards = ∅) (v) :
    T.guardsHold l v := by intro g hg; rw [empty] at hg; cases hg

private theorem no_terminal (J : CExpr) : Local.terminal ∉ J.form.current.locals := by
  induction J with
  | pred _ => simp [CExpr.form,Section3.TransitionForm.ofState,Section3.StateForm.ofLocal]
  | next _ => simp [CExpr.form,Section3.TransitionForm.ofNextState,Section3.StateForm.empty]
  | conj J K hJ hK =>
    change Local.terminal ∉ J.form.current.locals ∪ K.form.current.locals
    intro ht
    exact ht.elim hJ hK

def monitorEdge01 : {e // e ∈ Monitor.edge} := ⟨(mode0,s1.incoming,mode1),edge01⟩
def monitorEdge12 : {e // e ∈ Monitor.edge} := ⟨(mode1,s2.incoming,mode2),edge12⟩

theorem jump01_raw : Monitor.jump monitorEdge01 (mon0 1 0 (by norm_num) le_rfl).val
    (mon1 1 (by norm_num)).val := by
  refine ⟨rfl,rfl,guards_empty _ H1.guards_empty _,?_,rfl,?_⟩
  · intro c
    rfl
  · exact Or.inl ⟨by change (1 : ℝ) < 2; norm_num, fun ht => no_terminal H1 ht.1⟩
theorem jump12_raw : Monitor.jump monitorEdge12 (mon1 1 (by norm_num)).val
    (mon2 1 (by norm_num)).val := by
  refine ⟨rfl,rfl,guards_empty _ H2.guards_empty _,?_,rfl,?_⟩
  · intro c
    rfl
  · exact Or.inl ⟨by change (1 : ℝ) < 2; norm_num, fun ht => no_terminal H2 ht.1⟩

def joined0 (t x : ℝ) (ct : t < 2) (hx : 0 ≤ x) : Product.State :=
  T.canonicalJoinState Plant ready 2 (plantPoint false x (fun _ => hx)) (mon0 t x ct hx)
    (by intro z; rfl)
def joined1 : Product.State :=
  T.canonicalJoinState Plant ready 2 plantBoundary (mon1 1 (by norm_num)) (by intro z; rfl)
def joined2 (t : ℝ) (ct : t < 2) : Product.State :=
  T.canonicalJoinState Plant ready 2 plantAfter (mon2 t ct) (by intro z; rfl)

theorem product_jump01 : Product.DiscreteStep
    (joined0 1 0 (by norm_num) le_rfl) joined1 := by
  apply (Plant.parallelOn_discrete_iff Monitor T.canonicalSystemName T.canonicalMonitorName _ _).2
  change ∃ l₁ l₂, _
  refine ⟨none,some s1.incoming,by simp,rfl,edge01,rfl,?_⟩
  exact ⟨monitorEdge01,rfl,jump01_raw⟩
theorem product_jump12 : Product.DiscreteStep joined1 (joined2 1 (by norm_num)) := by
  apply (Plant.parallelOn_discrete_iff Monitor T.canonicalSystemName T.canonicalMonitorName _ _).2
  change ∃ l₁ l₂, _
  refine ⟨some (),some s2.incoming,by simp,rfl,edge12,?_,?_⟩
  · exact ⟨⟨(false,(),true),rfl⟩,rfl,rfl,rfl⟩
  · exact ⟨monitorEdge12,rfl,jump12_raw⟩



def joinedValue (t x : ℝ) : T.CanonicalCompositionVar → ℝ :=
  T.canonicalJoinValue (fun _ => x) (monitorValue t x)

def curve0 (u : Set.Icc (0:ℝ) 1) := joinedValue u.val ((1-u.val)/2)
def curve2 (u : Set.Icc (0:ℝ) (1/2)) := joinedValue (1+u.val) 2

private theorem joined0_value (t x : ℝ) (ct hx) :
    (joined0 t x ct hx).val.2 = joinedValue t x := rfl
private theorem joined2_value (t : ℝ) (ct) :
    (joined2 t ct).val.2 = joinedValue t 2 := rfl

private theorem curve0_start : curve0 ⟨0,by simp⟩ =
    (joined0 0 (1/2) (by norm_num) (by norm_num)).val.2 := by
  change joinedValue 0 ((1-0)/2) = joinedValue 0 (1/2)
  norm_num
private theorem curve0_finish : curve0 ⟨1,by simp⟩ =
    (joined0 1 0 (by norm_num) le_rfl).val.2 := by
  change joinedValue 1 ((1-1)/2) = joinedValue 1 0
  norm_num
private theorem curve2_start : curve2 ⟨0,by simp⟩ = (joined2 1 (by norm_num)).val.2 := by
  change joinedValue (1+0) 2 = joinedValue 1 2
  norm_num
private theorem curve2_finish : curve2 ⟨1/2,by simp⟩ =
    (joined2 (3/2) (by norm_num)).val.2 := by
  change joinedValue (1+1/2) 2 = joinedValue (3/2) 2
  norm_num

theorem first_flow : Product.ContinuousStep
    (joined0 0 (1/2) (by norm_num) (by norm_num))
    (joined0 1 0 (by norm_num) le_rfl) 1 curve0 := by
  refine ⟨rfl,curve0_start,curve0_finish,?_⟩
  intro u
  constructor
  · change ((1-u.val)/2 = (1:ℝ)/2-u.val/2) ∧
      (∀ c : T.clocks, u.val = 0+u.val) ∧ u.val = 0+u.val
    exact ⟨by ring,by simp⟩
  · have ct : u.val < 2 := by
      have upper := u.property.2
      norm_num at upper
      linarith
    have hx : 0 ≤ (1-u.val)/2 := by
      have upper := u.property.2
      norm_num at upper
      linarith
    exact (joined0 u.val ((1-u.val)/2) ct hx).property

theorem second_flow : Product.ContinuousStep (joined2 1 (by norm_num))
    (joined2 (3/2) (by norm_num)) (1/2) curve2 := by
  refine ⟨rfl,curve2_start,curve2_finish,?_⟩
  intro u
  constructor
  · change (2:ℝ) = 2 ∧ (∀ c : T.clocks, 1+u.val = 1+u.val) ∧ 1+u.val = 1+u.val
    exact ⟨rfl,fun _ => rfl,rfl⟩
  · have ct : 1+u.val < 2 := by
      have upper := u.property.2
      norm_num at upper
      linarith
    exact (joined2 (1+u.val) ct).property

theorem product_initial : (joined0 0 (1/2) (by norm_num) (by norm_num)).val ∈
    Product.initial := by
  refine ⟨⟨rfl,rfl⟩,?_⟩
  refine ⟨s0.incoming,initial0,monitorValue 0 (1/2),guards_empty _ H0.guards_empty _,?_⟩
  have eq : (T.canonicalJoinValue (fun _ => (1:ℝ)/2) (monitorValue 0 (1/2)) ∘
      T.canonicalMonitorCoordinate) = monitorValue 0 (1/2) := by
    funext z
    exact T.canonicalJoinValue_monitor _ _ (by intro x; rfl) z
  change (T.canonicalJoinValue (fun _ => (1:ℝ)/2) (monitorValue 0 (1/2)) ∘
      T.canonicalMonitorCoordinate) = T.initialReset s0.incoming.resets (monitorValue 0 (1/2))
  rw [eq,show s0.incoming.resets = ClockResetSet.empty from H0.no_resets.1]
  funext z
  cases z with
  | inl x => rfl
  | inr c => cases c <;> rfl

def augmented : FiniteSignal T.CanonicalCompositionVar :=
  ⟨2,by norm_num,fun t => joinedValue t.val (observed.value t ())⟩

theorem source_projection : augmented.reindex T.canonicalSystemCoordinate = observed := by
  rfl

noncomputable def productExecution : Product.PrelimExecution augmented where
  count := 2
  nonempty := by decide
  initialState := joined0 0 (1/2) (by norm_num) (by norm_num)
  initial_mem := product_initial
  start := fun i => if i.val = 0 then joined0 0 (1/2) (by norm_num) (by norm_num)
    else joined2 1 (by norm_num)
  finish := fun i => if i.val = 0 then joined0 1 0 (by norm_num) le_rfl
    else joined2 (3/2) (by norm_num)
  boundary := ![0,1,3/2]
  first_zero := rfl
  increasing := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at *
  last_le_horizon := by norm_num [augmented]
  duration := fun i => if i.val = 0 then 1 else 1/2
  duration_eq := by intro i; fin_cases i <;> norm_num
  curve := fun i u => if i.val = 0 then joinedValue u.val ((1-u.val)/2)
    else joinedValue (1+u.val) 2
  continuousStep := by
    intro i
    fin_cases i
    · exact first_flow
    · exact second_flow
  initialSteps := .refl
  discreteSteps := by
    intro i hi
    change i.val+1 < 2 at hi
    have same : i = ⟨0,by decide⟩ := Fin.ext (by change i.val = 0; omega)
    subst i
    exact (Relation.TransGen.single product_jump01).tail product_jump12
  signal_eq := by
    intro i t ht
    fin_cases i
    · have upper : t.val < 1 := ht.2
      change joinedValue t.val (observed.value t ()) = joinedValue (t.val-0) ((1-(t.val-0))/2)
      simp [observed,signal,upper]
    · have lower : 1 ≤ t.val := ht.1
      change joinedValue t.val (observed.value t ()) = joinedValue (1+(t.val-1)) 2
      simp [observed,signal,not_lt_of_ge lower]

theorem ordinary_product_goal : Product.PrelimReachesState augmented
    (T.canonicalProductGoal Plant ready 2) := by
  refine ⟨productExecution,joined2 1 (by norm_num),?_,?_⟩
  · exact final2
  · refine Or.inl ⟨⟨1,by decide⟩,⟨0,by norm_num⟩,?_⟩
    change (joined2 1 _).val = ((joined2 1 _).val.1,joinedValue (1+0) 2)
    rw [add_zero]
    rfl


theorem input_normalized : rootF.NormalizedReady :=
  .and (.until (.atom leftAtom) (.atom witnessAtom)) (.until .truth (.atom laterAtom))
def input : Formula.NormalizedInput Unit := ⟨rootF,input_normalized⟩

theorem atom_origin (a : AtomicProposition Unit) (ha : Formula.IsSubformula (.atom a) rootF) :
    a = leftAtom ∨ a = witnessAtom ∨ a = laterAtom := by
  cases ha with
  | and_left ha =>
    cases ha with
    | until_left ha => cases ha; exact Or.inl rfl
    | until_right ha => cases ha; exact Or.inr (Or.inl rfl)
  | and_right ha =>
    cases ha with
    | until_left ha => cases ha
    | until_right ha => cases ha; exact Or.inr (Or.inr rfl)

theorem input_nonStrict (a : AtomicProposition Unit) (ha : Formula.IsSubformula (.atom a) rootF) :
    a.relation = .ge := by
  rcases atom_origin a ha with rfl | rfl | rfl <;> rfl

theorem input_functions_continuous (a : AtomicProposition Unit)
    (ha : Formula.IsSubformula (.atom a) rootF) : Continuous a.function := by
  rcases atom_origin a ha with rfl | rfl | rfl <;>
    dsimp [leftAtom,witnessAtom,laterAtom] <;> fun_prop

/-- The full observed signal meets the well-behavedness definition in Section 5. -/
theorem observed_atom_right_continuous : SignalAtomRightContinuous observed rootF := by
  obtain ⟨e, full, well⟩ := HybridAutomaton.IsPrelimTrajectory.exists_wellBehaved_execution
    Plant actual_system_signal rootF plant_continuous_flows input_functions_continuous
  exact well.signalAtomRightContinuous full

/-- The atom on the following open interval extends to the signal singleton.
The intermediate product visit reads a different valuation. -/
theorem next_atom_at_signal_singleton :
    let t : observed.Time := ⟨1, by constructor <;> norm_num [observed, signal]⟩
    laterAtom.Holds (observed.value t) ∧
      ¬ laterAtom.Holds (fun x => joined1.val.2 (T.canonicalSystemCoordinate x)) := by
  dsimp only
  constructor
  · apply atom_at_left_of_right_continuous observed laterAtom rfl _ 2 (by norm_num)
      (observed_atom_right_continuous laterAtom (.and_right (.until_right (.refl _))) _)
    intro u after _
    change (1 : ℝ) < u.val at after
    change 0 ≤ (if u.val < 1 then (1-u.val)/2 else 2) - 1
    rw [if_neg (not_lt_of_ge after.le)]
    norm_num
  · change ¬ (0 : ℝ) ≤ 0 - 1
    norm_num

/-- The unique system jump is already in normal form. At the ordinary
product boundary the intermediate valuation differs from the observed one,
despite right continuity of every input atom on the full system signal. -/
theorem normalized_right_continuous_singleton_mismatch :
    let t : observed.Time := ⟨1, by constructor <;> norm_num [observed, signal]⟩
    Plant.IsPrelimTrajectory observed ∧ SignalAtomRightContinuous observed rootF ∧
    (∀ a b c, ¬ (Plant.DiscreteStep a b ∧ Plant.DiscreteStep b c)) ∧
    productExecution.boundary ⟨1, by decide⟩ = t.val ∧
    Product.DiscreteStep (productExecution.finish ⟨0, by decide⟩) joined1 ∧
    Product.DiscreteStep joined1 (productExecution.start ⟨1, by decide⟩) ∧
    joined1.val.2 (T.canonicalSystemCoordinate ()) ≠ observed.value t () := by
  dsimp only
  refine ⟨actual_system_signal, observed_atom_right_continuous,
    plant_no_consecutive_zero_time_jumps, rfl, product_jump01, product_jump12, ?_⟩
  change (0 : ℝ) ≠ (if (1 : ℝ) < 1 then (1 - 1) / 2 else 2)
  norm_num

/-- A stronger requirement from the left would exclude this reset. -/
theorem observed_not_left_continuous_at_jump :
    let t : observed.Time := ⟨1, by constructor <;> norm_num [observed, signal]⟩
    ¬ ContinuousWithinAt (fun u : observed.Time => observed.value u ()) (Set.Iic t) t := by
  dsimp only
  intro hc
  obtain ⟨δ, hδ, close⟩ := Metric.continuousWithinAt_iff.mp hc 1 zero_lt_one
  let d := min δ 1 / 2
  have hd : 0 < d := half_pos (lt_min hδ zero_lt_one)
  have small : d < δ := by dsimp [d]; linarith [min_le_left δ (1 : ℝ)]
  have bound : d ≤ 1 / 2 := by dsimp [d]; linarith [min_le_right δ (1 : ℝ)]
  let u : observed.Time := ⟨1-d, by change 0 ≤ 1-d ∧ 1-d < 2; constructor <;> linarith⟩
  have near := close (x := u) (by change 1-d ≤ 1; linarith)
    (by change |(1-d)-1| < δ; rw [show (1-d)-1 = -d by ring, abs_neg, abs_of_pos hd]; exact small)
  change |(if 1-d < 1 then (1-(1-d))/2 else 2) - (if (1:ℝ) < 1 then _ else 2)| < 1 at near
  rw [if_pos (by linarith), if_neg (lt_irrefl _), abs_lt] at near
  linarith [near.1]

theorem no_recognizing_partition (P : IntervalPartition observed.domain) :
    ¬ T.recognizes Generated.labels_finite observed P := by
  intro recognized
  exact input_false (RawFiniteness.finiteTableau_sound Set.univ rootF observed P recognized)

theorem no_completed_accepting_observation :
    ¬ ∃ e : T.CanonicalExecution ready 2 observed, e.goal := by
  rintro ⟨e,goal⟩
  have correctness := RawFiniteness.canonical_translation_correctness (Clock := Nat)
    Set.univ input Set.finite_univ (by simp) input_nonStrict observed
  obtain ⟨P,_,recognized⟩ := correctness.2.2 e goal
  exact no_recognizing_partition P recognized

/-- A whole system signal and an ordinary product goal do not, by
 themselves, supply a completed accepting observation of that signal. -/
theorem ordinary_goal_without_completed_observation :
    Plant.IsPrelimTrajectory (augmented.reindex T.canonicalSystemCoordinate) ∧
    Product.PrelimReachesState augmented (T.canonicalProductGoal Plant ready 2) ∧
    ¬ ∃ e : T.CanonicalExecution ready 2 observed, e.goal :=
  ⟨source_projection.symm ▸ actual_system_signal,ordinary_product_goal,
    no_completed_accepting_observation⟩

/-- For the ordinary reachability reading, changing the existential system
signal cannot repair the mismatch: the witness atom fails on every full run. -/
theorem no_system_signal_satisfies_input {σ : FiniteSignal Unit}
    (trajectory : Plant.IsPrelimTrajectory σ) :
    ¬ σ.Satisfies rootF ⟨0, le_rfl, σ.horizon_pos⟩ := by
  obtain ⟨e, full⟩ := trajectory
  intro truth
  obtain ⟨t, _, witness, _⟩ := truth.1
  have inside : t.val ∈ Set.Ico (e.boundary 0) (e.boundary (Fin.last e.count)) := by
    rw [show e.boundary 0 = 0 from e.first_zero, show e.boundary (Fin.last e.count) = σ.horizon from full]
    exact t.property
  obtain ⟨i, lo, hi⟩ := IntervalPartition.exists_boundary_piece e.boundary inside
  have obs := e.signal_eq i t ⟨lo, hi⟩
  change t.val < e.boundary i.succ at hi
  have dur : (e.duration i : ℝ) = e.boundary i.succ - e.boundary i.castSucc := e.duration_eq i
  let u : Set.Icc (0 : ℝ) (e.duration i) := ⟨t.val - e.boundary i.castSucc,
    sub_nonneg.mpr lo, by linarith [dur]⟩
  have value : σ.value t () = e.curve i u () := congrFun obs ()
  change 0 ≤ -σ.value t () at witness
  rw [value] at witness
  have flow := (e.continuousStep i).evolves
  by_cases before : (e.start i).val.1 = false
  · let v : Set.Icc (0 : ℝ) (e.duration i) := ⟨e.duration i, by simp⟩
    have fu := (flow u).1
    have fv := (flow v).1
    have nonneg := (flow v).2 before
    simp only [Plant, before, if_true] at fu fv
    have earlier : u.val < v.val := by
      change t.val - e.boundary i.castSucc < (e.duration i : ℝ)
      linarith [dur]
    change 0 ≤ e.curve i v () at nonneg
    change e.curve i u () = e.curve i ⟨0, by simp⟩ () - u.val / 2 at fu
    change e.curve i v () = e.curve i ⟨0, by simp⟩ () - v.val / 2 at fv
    linarith
  · have reset {a b : Plant.State} (step : Plant.DiscreteStep a b) : b.val.2 () = 2 := by
      obtain ⟨_, _, _, jump⟩ := step
      exact jump.2
    have initialValue : (e.start i).val.2 () = 2 := by
      obtain ⟨k, live⟩ := i
      cases k with
      | zero =>
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp e.initialSteps with eq | moves
        · exact False.elim (before (eq ▸ e.initial_mem.1))
        · obtain ⟨_, _, step⟩ := Relation.TransGen.tail'_iff.mp moves
          exact reset step
      | succ k =>
        obtain ⟨_, _, step⟩ := Relation.TransGen.tail'_iff.mp
          (e.discreteSteps ⟨k, by omega⟩ live)
        exact reset step
    have fu := (flow u).1
    simp [Plant, before] at fu
    have zero := congrFun (e.continuousStep i).2.1 ()
    linarith

/-- No initial system jumps were used, and the system execution continues
beyond the signal horizon under discussion. -/
theorem longer_execution_same_observed_values (t : observed.Time) (u : longer.Time)
    (same : t.val = u.val) : observed.value t = longer.value u := by
  funext x
  change (if t.val < 1 then (1-t.val)/2 else 2) =
    (if u.val < 1 then (1-u.val)/2 else 2)
  rw [same]

run_elab do
  for name in #[``initial0, ``edge01, ``edge12, ``final2,
      ``ordinary_product_goal, ``input_false, ``actual_system_signal,
      ``actual_longer_system_signal, ``plant_no_consecutive_zero_time_jumps,
      ``plant_continuous_flows, ``input_functions_continuous,
      ``observed_atom_right_continuous, ``observed_not_left_continuous_at_jump,
      ``next_atom_at_signal_singleton, ``normalized_right_continuous_singleton_mismatch,
      ``no_completed_accepting_observation, ``ordinary_goal_without_completed_observation,
      ``no_system_signal_satisfies_input] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Normalized product audit: {name}: unexpected axiom {ax}"


end CanonicalProductObservationCounterexample
