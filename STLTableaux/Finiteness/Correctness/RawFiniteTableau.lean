/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Bounds.SelectedSideBounds
import STLTableaux.Finiteness.Inventory.ClockSupport
import STLTableaux.Finiteness.Derivation.Selection.SelectedSuccessorOrigins
import STLTableaux.Finiteness.Derivation.NextInputNormalization
import STLTableaux.Finiteness.Derivation.EmptyStateCompletion
import STLTableaux.Finiteness.Correctness.RawSimplifiedTableauPaths
import STLTableaux.Finiteness.Correctness.RawSimplifiedTableauCorrectness
import STLTableaux.Finiteness.Correctness.SimplifiedTableauPaths
import STLTableaux.Finiteness.Derivation.CompletedFreeClocks
import STLTableaux.Finiteness.Inventory.RootTableauInventory
import STLTableaux.Finiteness.ClockAllocation.PhysicalClockLayout
import STLTableaux.Finiteness.ClockAllocation.InitialSlotFrame
import STLTableaux.Tableau.Correctness.GeneratorPathCompleteness
import STLTableaux.Syntax.InputSyntax

/-! The finite tableau of Theorem 4.37 restricts the simplified tableau
(Definition D.4) to a fixed finite set of clocks and a finite set of states. -/
namespace STLTableau.Section4.RawFiniteness
open Finiteness
open Section3 ResetTrimming
local notation "StateForm" => Section3.StateForm
local notation "TransitionForm" => Section3.TransitionForm

variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]

noncomputable def simplifiedTableau (X : Set Var) (Q : Set Clock) (root : Formula Var) :=
  RawPairedTableau.tableau X Q (plainInitialState root) RawCompletedDerivation.Admitted

omit [DecidableEq Clock] in
noncomputable def finiteRootClocks (root : Formula Var) : Finset Clock :=
  Finiteness.finiteRootClocks root

omit [DecidableEq Clock] in
noncomputable def finiteRootInventory (root : Formula Var) : Set (TransitionForm Clock Var) :=
  Finiteness.finiteRootInventory root

omit [DecidableEq Clock] in
noncomputable def finitePairInventory (root : Formula Var) : Set (ClosureState Clock Var) :=
  Finiteness.finitePairInventory root

/-- Restrict the simplified tableau to the finite inventory. -/
noncomputable def finiteTableau (X : Set Var) (root : Formula Var) :
    Tableau Clock Var (ClosureState Clock Var) :=
  Subgraph.restrict (simplifiedTableau X ((finiteRootClocks root : Finset Clock) : Set Clock) root)
    (finitePairInventory root)

/-- The fixed clock field constrains the whole literal current/next support,
including guards and reset names, in both the form and stored generator. -/
theorem finiteTableau_state_clock_support (X : Set Var) (root : Formula Var)
    {s : ClosureState Clock Var} (hs : s ∈ (finiteTableau X root).states) :
    s.form.allClocks ⊆ ((finiteRootClocks (Clock := Clock) root : Finset Clock) : Set Clock) ∧
      (Section3.TransitionForm.ofState s.generator).allClocks ⊆
        ((finiteRootClocks (Clock := Clock) root : Finset Clock) : Set Clock) :=
  ⟨FiniteInventory.transition_allClocks_subset _ _ hs.2.1,
    FiniteInventory.transition_allClocks_subset _ _ hs.2.2⟩

section
variable (X : Set Var) (root : Formula Var)
local notation "FinTab" => finiteTableau (Clock := Clock) X root
local notation "labs" => Generated.labels (Clock := Clock) (Var := Var)
local notation "hfin" => Generated.labels_finite (Clock := Clock) (Var := Var)

theorem finiteTableau_edge_input
    {e : ClosureState Clock Var × EdgeLabel Clock × ClosureState Clock Var}
    (h : e ∈ (FinTab).edges) :
    ∃ M, e.1.form.nextPart = some M ∧ RawCompletedDerivation.Admitted M e.2.2.form := by
  obtain ⟨M, hn, hM, _⟩ := h.1.2.2
  exact ⟨M, hn, hM⟩

theorem finiteTableau_no_final_edge {q q' : ClosureState Clock Var} {l : EdgeLabel Clock}
    (final : q ∈ (FinTab).final) (edge : (q, l, q') ∈ (FinTab).edges) : False := by
  obtain ⟨M, next, _⟩ := finiteTableau_edge_input X root edge
  have missing : q.form.nextPart = none := final.1
  rw [missing] at next
  contradiction

theorem finiteTableau_edge_states
    {e : ClosureState Clock Var × EdgeLabel Clock × ClosureState Clock Var}
    (h : e ∈ (FinTab).edges) : e.1 ∈ (FinTab).states ∧ e.2.2 ∈ (FinTab).states :=
  h.2

theorem finiteTableau_edge_incoming
    {e : ClosureState Clock Var × EdgeLabel Clock × ClosureState Clock Var}
    (h : e ∈ (FinTab).edges) : e.2.1 = e.2.2.incoming := by
  obtain ⟨_, _, _, eq⟩ := h.1.2.2
  exact eq

theorem finiteTableau_trace_closed (p : Path Clock (ClosureState Clock Var))
    (hr : p.run FinTab) : (p.trace labs hfin).freeClocks = ∅ := by
  have hp := (Subgraph.run_iff _ _ p).1 hr |>.1
  let Q : Set Clock := (finiteRootClocks root : Finset Clock)
  have hp' := RawPairedTableau.forget_run X Q (plainInitialState root)
    RawCompletedDerivation.Admitted p hp
  have hroot : (plainInitialState (Clock := Clock) root).freeClocks = ∅ := by
    ext c
    simp [plainInitialState, Section3.StateForm.ofLocal, Section3.StateForm.freeClocks,
      Section3.StateForm.guardClocks, Section3.StateForm.localClocks, Local.freeClocks,
      Local.toJudgement, Section3.Judgement.freeClocks]
  have ht := JudgementTableau.fullTrace_closed_of_run X Q (plainInitialState root)
    RawCompletedDerivation.Admitted (fun _ _ h => h.free_subset)
    (JudgementTableau.forgetGenerator p) hp' hroot
  rw [← JudgementTableau.ordinary_trace_forward]
  exact Set.eq_empty_of_subset_empty (ht ▸ ordinaryTrace_free_subset_fullTrace _)

end

private def finiteStateCode (X : Set Var) (root : Formula Var)
    (s : ↥(finiteTableau (Clock := Clock) X root).states) :
    ↥(finiteRootInventory (Clock := Clock) root) ×
      ↥(finiteRootInventory (Clock := Clock) root) :=
  (⟨s.val.form,s.property.2.1⟩, ⟨.ofState s.val.generator,s.property.2.2⟩)

private theorem finiteStateCode_injective (X : Set Var) (root : Formula Var) :
    Function.Injective (finiteStateCode (Clock := Clock) X root) := by
  intro ⟨⟨F,M⟩, hs⟩ ⟨⟨G,N⟩, ht⟩ he
  apply Subtype.ext
  have hF : F = G := congrArg (fun s => s.1.val) he
  have hM : M = N := congrArg (fun s => s.2.val.current) he
  cases hF
  cases hM
  rfl

omit [DecidableEq Clock] in
private theorem finiteRootInventory_finite (root : Formula Var) :
    (finiteRootInventory (Clock := Clock) root).Finite :=
  FiniteInventory.sparse_transition_finite _ _

theorem finiteTableau_states_finite (X : Set Var) (root : Formula Var) :
    (finiteTableau (Clock := Clock) X root).states.Finite := by
  haveI := Set.finite_coe_iff.mpr (finiteRootInventory_finite (Clock := Clock) root)
  exact Set.finite_coe_iff.mp (Finite.of_injective _ (finiteStateCode_injective X root))

theorem finiteTableau_state_card_le (X : Set Var) (root : Formula Var) :
    Nat.card ↥(finiteTableau (Clock := Clock) X root).states ≤
      2 ^ (372 * literalFormulaSize root * Finiteness.formulaResolution root + 14) := by
  let A := ↥(finiteRootInventory (Clock := Clock) root)
  haveI : Finite A := Set.finite_coe_iff.mpr (finiteRootInventory_finite (Clock := Clock) root)
  let e := 186 * literalFormulaSize root * Finiteness.formulaResolution root + 7
  have hA : Nat.card A ≤ 2 ^ e :=
    (FiniteInventory.transition_card_le _ _ _).trans
      (Nat.pow_le_pow_right (by omega) (SharedSpare.exponent (Clock := Clock) root))
  calc
    _ ≤ Nat.card (A × A) := Nat.card_le_card_of_injective _ (finiteStateCode_injective X root)
    _ = Nat.card A * Nat.card A := Nat.card_prod _ _
    _ ≤ 2 ^ e * 2 ^ e := Nat.mul_le_mul hA hA
    _ = _ := by rw [← pow_add]; congr 1; dsimp [e]; ring

theorem finiteTableau_clocks_finite (X : Set Var) (root : Formula Var) :
    (finiteTableau (Clock := Clock) X root).clocks.Finite := Finset.finite_toSet _

theorem finiteTableau_edges_finite (X : Set Var) (root : Formula Var) :
    (finiteTableau (Clock := Clock) X root).edges.Finite := by
  let T := finiteTableau (Clock := Clock) X root
  have hS : T.states.Finite := finiteTableau_states_finite X root
  refine ((hS.prod hS).image (fun p => (p.1,p.2.incoming,p.2))).subset ?_
  rintro ⟨s,e,t⟩ he
  have h : (s,e,t) ∈ T.edges := he
  have heq := finiteTableau_edge_incoming X root h
  exact ⟨(s,t), finiteTableau_edge_states X root h,
    congrArg (fun l => (s,l,t)) heq.symm⟩

theorem finiteTableau_initial_finite (X : Set Var) (root : Formula Var) :
    (finiteTableau (Clock := Clock) X root).initial.Finite := by
  let T := finiteTableau (Clock := Clock) X root
  have hS : T.states.Finite := finiteTableau_states_finite X root
  refine (hS.image (fun s => (s.incoming,s))).subset ?_
  rintro ⟨e,s⟩ he
  have h : (e,s) ∈ T.initial := he
  exact ⟨s,h.2,congrArg (fun l => (l,s)) h.1.2.2.symm⟩

theorem finiteTableau_final_finite (X : Set Var) (root : Formula Var) :
    (finiteTableau (Clock := Clock) X root).final.Finite :=
  (finiteTableau_states_finite X root).subset (fun _ h => h.2)

/-- A signature of resolution r reserves r left names and r + 1 right names. -/
theorem finiteTableau_clocks_exact (X : Set Var) (root : Formula Var) :
    Nat.card ↥(finiteTableau (Clock := Clock) X root).clocks =
      ∑ u ∈ rootTemporalSignatures root, (2 * intervalResolution u.2.1 + 1) := by
  change Nat.card ↥((SharedSpare.palette root : Finset Clock) : Set Clock) = _
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, SharedSpare.exact_count]

theorem finiteTableau_clock_card_le_size (X : Set Var) (root : Formula Var) :
    Nat.card ↥(finiteTableau (Clock := Clock) X root).clocks ≤
      literalFormulaSize root * (2 * Finiteness.formulaResolution root + 1) := by
  rw [finiteTableau_clocks_exact]
  calc
    _ ≤ ∑ _u ∈ rootTemporalSignatures root, (2 * Finiteness.formulaResolution root + 1) := by
      apply Finset.sum_le_sum
      intro u hu
      have h := signature_resolution_le root u hu
      omega
    _ = (rootTemporalSignatures root).card * (2 * Finiteness.formulaResolution root + 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((root_temporal_signatures_card_le_plain root).trans
      (root_inventory_card_le_literal_size root))

theorem finiteTableau_clock_card_le (X : Set Var) (root : Formula Var) :
    Nat.card ↥(finiteTableau (Clock := Clock) X root).clocks ≤
      3 * literalFormulaSize root * Finiteness.formulaResolution root := by
  apply (finiteTableau_clock_card_le_size X root).trans
  have h := Nat.mul_le_mul_left (literalFormulaSize root) (Finiteness.formula_resolution_pos root)
  nlinarith

/-- All actual pairs lie in the linear set bounded by SharedSpare.pairs_card. -/
theorem finiteTableau_pairing (X : Set Var) (root : Formula Var) {s : ClosureState Clock Var}
    (hs : s ∈ (finiteTableau X root).states) :
    SharedSpare.Paired root s.generator ∧ SharedSpare.Paired root s.form.current ∧
      ∀ M, s.form.nextPart = some M → SharedSpare.Paired root M :=
  ⟨SharedSpare.paired_of_within root hs.2.2.1, SharedSpare.paired_of_within root hs.2.1.1,
    fun _ hm => SharedSpare.paired_of_within root (hs.2.1.2 _ hm)⟩

omit [DecidableEq Clock] [Infinite Clock] in
private theorem trimState_plainInitial (root : Formula Var) :
    trimState (plainInitialState (Clock := Clock) root) = plainInitialState root := by
  classical
  refine Section3.StateForm.ext_components (S := trimState (plainInitialState root))
    (T := plainInitialState root) rfl ?_ rfl
  apply (ClockResetSet.mk.injEq _ _ _ _).mpr
  funext c
  change (if c ∈ (plainInitialState (Clock := Clock) root).localClocks then
    (none : Option NNReal) else none) = none
  split <;> rfl

/-- An induced subgraph. No test on pending judgments, intermediate
configurations or the sum across two time positions is imposed. -/
noncomputable def sideBoundedTableau (X : Set Var) (root : Formula Var) :=
  Subgraph.restrict (finiteTableau (Clock := Clock) X root) {s | SideBounds.Selected s}

omit [DecidableEq Clock] [Infinite Clock] in
private theorem allStates_mono {A B : Set (ClosureState Clock Var)} (h : A ⊆ B)
    (p : Path Clock (ClosureState Clock Var)) (hp : Subgraph.AllStates A p) :
    Subgraph.AllStates B p := by
  induction p with
  | last => exact h hp
  | step e s t ih => exact ⟨h hp.1, ih hp.2⟩

omit [DecidableEq Clock] in
/-- Simultaneous label and slot bounds on a completed state. -/
def Certified (root : Formula Var) (s : ClosureState Clock Var) : Prop :=
  (SideBounds.Selected s ∧ SideBounds.Joint s.form.current) ∧
    WithinBudget root s.generator ∧ ∀ M, s.form.nextPart = some M → WithinBudget root M

/-- A certificate for a stored state, with the input and output before trimming.
The incoming permutation is extended on the entire input support. In the
successor case the next frame uses that very extension, with the reset and
elapsed valuation at the next position. This predicate is not a graph filter. -/
def Assigned (root : Formula Var) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (s : ClosureState Clock Var) : Prop :=
  ∃ (β : ClockValuation Clock) (j : STLTableau.Judgement.Position P)
    (N : StateForm Clock Var) (O : InputOrigins σ P β j N)
    (inc e : Equiv.Perm Clock) (F : TransitionForm Clock Var),
    SharedSpare.PackedAt root O inc ∧ Nonempty (ResolvedCertificate N F) ∧
    (∀ c ∈ (TransitionForm.ofState N).allClocks, e c = inc c) ∧ F.holds σ P β j ∧
    s.generator = trimState (N.rename inc) ∧ s.form = trim (renameTransition e F) ∧
    ∀ M, F.nextPart = some M → ∀ hj : j.val < P.size,
      let β' := ClockResetSet.elapse (F.current.resets.apply β)
        (STLTableau.Judgement.duration P ⟨j.val,hj⟩)
      ∃ O' : InputOrigins σ P β' ⟨j.val+1,by omega⟩ M, SharedSpare.PackedAt root O' e

/-- Accepting path construction for Theorem 4.37. The path uses the
finite set of clocks determined by the input formula. -/
theorem finiteTableau_linked_path
    (X : Set Var) (root : Formula Var) (ready : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (plain : Judgement.holds σ P α k (.predicate (.plain root)))
    (stable : σ.StablePartition root P) :
    ∃ p : Path Clock (ClosureState Clock Var),
      p.run (finiteTableau X root) ∧ p.accepting (finiteTableau X root) ∧
      p.fullTrace.holds σ P α k ∧
      Subgraph.AllStates {s | Certified root s ∧ Assigned root σ P s} p ∧
      Subgraph.AllStates {s | Compact.Good root s} p ∧
      RawPairedTableau.Linked p ∧ p.firstState.generator = plainInitialState root := by
  classical
  let t := SharedSpare.table (Clock := Clock) root
  let Q : Set Clock := (finiteRootClocks root : Finset Clock)
  let L := FiniteInventory.locals (Finiteness.rootPlainFormulas root) t
  let G := FiniteInventory.guards t
  let R := FiniteInventory.resets t
  let Inv := fun (β : ClockValuation Clock) (j : STLTableau.Judgement.Position P)
    (N : StateForm Clock Var) => Nonempty (InputOrigins σ P β j N) ∧
      Finiteness.StateFormulasBelow root N ∧ ∃ J, SafeNormalization J (.ofState N)
  let Frame := fun (β : ClockValuation Clock) (j : STLTableau.Judgement.Position P)
    (N : StateForm Clock Var) (e : Equiv.Perm Clock) =>
      ∃ O : InputOrigins σ P β j N, SharedSpare.PackedAt root O e
  let O := plainInitialOrigins (Clock := Clock) root σ P α k ready plain stable
  have hi : Inv α k (plainInitialState root) :=
    ⟨⟨O⟩, Finiteness.plain_formulas_below root, ⟨.predicate (.plain root),.predicate _⟩⟩
  have hf : Frame α k (plainInitialState root) (Equiv.refl Clock) :=
    ⟨O,SharedSpare.initial O⟩
  have hroot : trimState ((plainInitialState (Clock := Clock) root).rename (Equiv.refl Clock)) =
      plainInitialState root := by
    have he : (plainInitialState (Clock := Clock) root).rename (Equiv.refl Clock) =
        plainInitialState root := by
      simp [plainInitialState, rename_state_local, Local.rename, Predicate.rename]
    rw [he, trimState_plainInitial]
  have h := path_of_local_extensions X Q σ P Inv Frame
    (fun s => s ∈ finitePairInventory root ∧
      (Certified root s ∧ Assigned root σ P s) ∧ Compact.Good root s)
    ?_ ?_ α α k (plainInitialState root) hi
    (Equiv.refl Clock) hf (fun _ _ => rfl)
  · rw [hroot] at h
    obtain ⟨p,hr,ha,htrace,hgood,links,start⟩ := h
    have hi := allStates_mono (B := finitePairInventory root) (fun _ hs => hs.1) p hgood
    have hb := allStates_mono (B := {s | Certified root s ∧ Assigned root σ P s})
      (fun _ hs => hs.2.1) p hgood
    have hg := allStates_mono (B := {s | Compact.Good root s}) (fun _ hs => hs.2.2) p hgood
    have hr' : p.run (finiteTableau X root) := (Subgraph.run_iff _ _ p).2 ⟨hr,hi⟩
    have ha' : p.accepting (finiteTableau X root) := (Subgraph.accepting_iff _ _ p).2 ⟨ha,hi⟩
    exact ⟨p, hr', ha', htrace, hb, hg, links, start⟩
  · intro β j N hI
    obtain ⟨O'⟩ := hI.1
    exact ⟨O'.holds, O'.fullInvariant, O'.stable.current, O'.ready.1,
      by simpa only [RawClosure.separated, ← RawClosure.syntax_predicate_clocks]
        using O'.private_current⟩
  · intro β j N hI incoming hFr
    obtain ⟨O',hp⟩ := hFr
    have hstored := stored_budget root hp.packed
    have hpack := hp
    obtain ⟨v,frame,hs,_,ok⟩ := hpack
    have hfit := hs.fit
    have hGenerator : FiniteInventory.Within L G R (N.rename incoming) :=
      SharedSpare.state_within frame.stateTyped (Finiteness.rootPlainFormulas root) incoming hfit ok
        (by
          intro φ hp
          exact Finiteness.subformula_mem_rootPlainFormulas (hI.2.1 (.predicate (.plain φ)) hp))
    have hGen : Section3.TransitionForm.ofState (trimState (N.rename incoming)) ∈
        finiteRootInventory root :=
      ⟨trimState_within hGenerator, by intro M hm; cases hm⟩
    have hin : SideBounds.WithinSide (trimState (N.rename incoming)) 0 :=
      SideBounds.input_side O' incoming rfl
    by_cases hne : N.locals.Nonempty
    · obtain ⟨J,W,owned,H,Er,F,tree,hnil,hInput,_,hFacts,_,hSuccessor⟩ :=
        O'.nonempty_selected_origin_step hne
      have hLocal := owned.local_mem_of_safe hInput
      obtain ⟨C,e,hAgree,hF,hTyped,hNextFrame⟩ :=
        SharedSpare.extend tree hI.2.1 hInput hLocal hnil hFacts hp
      have nextFacts (M : StateForm Clock Var)
          (hm : (trim (renameTransition e F)).nextPart = some M) :
          WithinBudget root M ∧ Compact.Spec root M (Compact.layout root M) ∧
          ∀ x ∈ (trimState (N.rename incoming)).freeClocks, x ∈ M.freeClocks →
            Compact.layout root (trimState (N.rename incoming)) x = Compact.layout root M x := by
        change (F.nextPart.map (Section3.StateForm.rename e)).map trimState = some M at hm
        cases hn : F.nextPart with
        | none => simp [hn] at hm
        | some D =>
          simp only [hn, Option.map_some, Option.some.injEq] at hm
          have hj : j.val < P.size := by
            by_contra hj
            have h := hF.2
            simp [hn,hj] at h
          subst M
          have sp := Compact.ready (hNextFrame D hn hj)
          have hb := tree.ledger_sources_below root hI.2.1 hInput hFacts.1 hFacts.2.1
          exact ⟨stored_budget root (hNextFrame D hn hj).packed, sp,
            Compact.compatible hp e hAgree hb hInput hLocal hnil hFacts hn sp⟩
      refine ⟨F,C,e,hAgree,hF,⟨⟨trim_within hTyped,hGen⟩,⟨
        ⟨⟨⟨hin, SideBounds.output_sides O' tree hLocal hnil hFacts e⟩,
          SideBounds.output_joint O' tree hLocal hnil hFacts e⟩, hstored,
          fun M hm => (nextFacts M hm).1⟩,
        ⟨β,j,N,O',incoming,e,F,hp,⟨C⟩,hAgree,hF,rfl,rfl,fun M hn hj => ⟨_,hNextFrame M hn hj⟩⟩⟩,
        ⟨Compact.ready hp, fun M hm => (nextFacts M hm).2⟩⟩,?_⟩
      intro M hn hj
      have hBelow := tree.realize.normalized_formulas_below hInput hFacts.1 root hI.2.1
      exact ⟨⟨hSuccessor hj M hn,hBelow.2 M hn,hFacts.1.next_input hn⟩,
        ⟨_,hNextFrame M hn hj⟩⟩
    · have he : N.locals = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      obtain ⟨J,hJ⟩ := hI.2.2
      have hz := hJ.weight_zero_of_locals_empty he
      let C : ResolvedCertificate N (.ofState N) :=
        ⟨J, J, J, PendingCompletionBase.resolve_zero J hz, hJ, hJ,
          PendingCompletionBase.erased_safe J hz hJ⟩
      refine ⟨.ofState N,C,incoming,(fun _ _ => rfl),⟨O'.holds,trivial⟩,
        ⟨?_,⟨?_,⟨β,j,N,O',incoming,incoming,.ofState N,hp,⟨C⟩,fun _ _ => rfl,⟨O'.holds,trivial⟩,
          rfl,rfl,by intro M hm; cases hm⟩⟩,
          ⟨Compact.ready hp, by intro M hm; cases hm⟩⟩,?_⟩
      · rw [rename_ofState]
        exact ⟨trim_within ⟨hGenerator, by intro M hm; cases hm⟩,hGen⟩
      · rw [rename_ofState]
        refine ⟨⟨⟨hin, ?_, by intro M hm; cases hm⟩, ?_⟩, hstored, by intro M hm; cases hm⟩
        · intro kind I φ
          have hc := hin kind I φ
          exact ⟨hc.1, hc.2.trans (Nat.zero_le _)⟩
        · intro kind I φ
          have hc := hin kind I φ
          exact (Nat.add_le_add hc.2 hc.1).trans_eq (Nat.zero_add _)
      · intro M hm
        cases hm

/-- Accepting path construction for Theorem 4.37. The path uses the
finite set of clocks determined by the input formula. -/
theorem finiteTableau_alternating_path
    (X : Set Var) (root : Formula Var) (ready : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (plain : Judgement.holds σ P α k (.predicate (.plain root)))
    (stable : σ.StablePartition root P) :
    ∃ p : Path Clock (ClosureState Clock Var),
      p.run (finiteTableau X root) ∧ p.accepting (finiteTableau X root) ∧
      p.fullTrace.holds σ P α k ∧
      Subgraph.AllStates {s | Certified root s ∧ Assigned root σ P s} p := by
  obtain ⟨p,hr,ha,ht,hc,_⟩ := finiteTableau_linked_path X root ready σ P α k plain stable
  exact ⟨p,hr,ha,ht,hc⟩

theorem finiteTableau_certified_path
    (X : Set Var) (root : Formula Var) (ready : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (plain : Judgement.holds σ P α k (.predicate (.plain root)))
    (stable : σ.StablePartition root P) :
    ∃ p : Path Clock (ClosureState Clock Var),
      p.run (finiteTableau X root) ∧ p.accepting (finiteTableau X root) ∧
      p.fullTrace.holds σ P α k ∧ Subgraph.AllStates {s | Certified root s} p := by
  obtain ⟨p,hr,ha,ht,hc⟩ := finiteTableau_alternating_path X root ready σ P α k plain stable
  exact ⟨p,hr,ha,ht,allStates_mono (fun _ h => h.1) p hc⟩

theorem sideBoundedTableau_accepting_path
    (X : Set Var) (root : Formula Var) (ready : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (plain : Judgement.holds σ P α k (.predicate (.plain root)))
    (stable : σ.StablePartition root P) :
    ∃ p : Path Clock (ClosureState Clock Var),
      p.run (sideBoundedTableau X root) ∧ p.accepting (sideBoundedTableau X root) ∧
      p.fullTrace.holds σ P α k := by
  obtain ⟨p,hr,ha,ht,hc⟩ := finiteTableau_certified_path X root ready σ P α k plain stable
  have hb := allStates_mono (B := {s | SideBounds.Selected s}) (fun _ h => h.1.1) p hc
  exact ⟨p, (Subgraph.run_iff _ _ p).2 ⟨hr,hb⟩,
    (Subgraph.accepting_iff _ _ p).2 ⟨ha,hb⟩, ht⟩

/-- Forget the side restrictions on the very same accepting path. -/
theorem finiteTableau_bounded_accepting_path
    (X : Set Var) (root : Formula Var) (ready : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (plain : Judgement.holds σ P α k (.predicate (.plain root)))
    (stable : σ.StablePartition root P) :
    ∃ p : Path Clock (ClosureState Clock Var),
      p.run (finiteTableau X root) ∧ p.accepting (finiteTableau X root) ∧
      p.fullTrace.holds σ P α k := by
  obtain ⟨p, hr, ha, ht⟩ := sideBoundedTableau_accepting_path X root ready σ P α k plain stable
  exact ⟨p, ((Subgraph.run_iff _ _ p).mp hr).1, ((Subgraph.accepting_iff _ _ p).mp ha).1, ht⟩

/-- Lemma D.5 (soundness of the simplified tableau) on any partition. -/
theorem simplifiedTableau_sound (X : Set Var) (Q : Set Clock) (root : Formula Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (h : (simplifiedTableau X Q root).recognizes Generated.labels_finite σ P) :
    σ.Satisfies root ⟨0,le_rfl,σ.horizon_pos⟩ := by
  obtain ⟨p,hr,ha,hs⟩ := h
  exact (simplified_fullTrace_and_formula_of_atomic X Q root p hr ha σ P _ (hs (fun _ => 0))).2

theorem finiteTableau_sound (X : Set Var) (root : Formula Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (h : (finiteTableau (Clock := Clock) X root).recognizes Generated.labels_finite σ P) :
    σ.Satisfies root ⟨0, le_rfl, σ.horizon_pos⟩ :=
  simplifiedTableau_sound X _ root σ P (Subgraph.recognizes_lift _ _ _ σ P h)

/-- Completeness in Theorem 4.37. On the given fully stable partition, one
bounded accepting run has a satisfied trace for every initial clock valuation. -/
theorem finiteTableau_alternating_allocation (X : Set Var) (root : Formula Var)
    (ready : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (stable : σ.StablePartition root P)
    (truth : σ.Satisfies root ⟨0, le_rfl, σ.horizon_pos⟩) :
    ∃ p : Path Clock (ClosureState Clock Var),
      p.run (finiteTableau X root) ∧ p.accepting (finiteTableau X root) ∧
      Subgraph.AllStates {s | Certified root s ∧ Assigned root σ P s} p ∧
      ∀ β, (p.trace Generated.labels Generated.labels_finite).holds σ P β ⟨0, by omega⟩ := by
  let α : ClockValuation Clock := fun _ => 0
  let k : STLTableau.Judgement.Position P := ⟨0,by omega⟩
  have plain : Judgement.holds σ P α k (.predicate (.plain root)) := by
    change if h : 0 < P.size then _ else False
    simp only [dif_pos (Generated.partition_size_pos σ P)]
    intro t ht
    exact ((stable ⟨0,Generated.partition_size_pos σ P⟩).stable
      ⟨0,le_rfl,σ.horizon_pos⟩ t (Generated.zero_mem_first_interval σ P) ht).mp truth
  obtain ⟨p,hr,ha,hs,hc⟩ := finiteTableau_alternating_path X root ready σ P α k plain stable
  exact ⟨p, hr, ha, hc, fun β =>
    ((p.trace Generated.labels Generated.labels_finite).holds_independent_of_initial_clocks σ P
      (finiteTableau_trace_closed X root p hr) α β k).1
      (Generated.atomic_trace_of_fullTrace p σ P α k hs)⟩

theorem finiteTableau_accepting_allocation (X : Set Var) (root : Formula Var)
    (ready : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (stable : σ.StablePartition root P)
    (truth : σ.Satisfies root ⟨0, le_rfl, σ.horizon_pos⟩) :
    ∃ p : Path Clock (ClosureState Clock Var),
      p.run (finiteTableau X root) ∧ p.accepting (finiteTableau X root) ∧
      Subgraph.AllStates {s | Certified root s} p ∧
      ∀ β, (p.trace Generated.labels Generated.labels_finite).holds σ P β ⟨0, by omega⟩ := by
  obtain ⟨p,hr,ha,hc,ht⟩ :=
    finiteTableau_alternating_allocation (Clock := Clock) X root ready σ P stable truth
  exact ⟨p,hr,ha,allStates_mono (fun _ h => h.1) p hc,ht⟩

/-- Keep any set of completed states containing the certified witnesses.
All surviving edges, their incoming labels and the initial labels are unchanged. -/
theorem recognizes_of_keeps_certified (X : Set Var) (root : Formula Var)
    (ready : root.MixedReady) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (stable : σ.StablePartition root P) (A : Set (ClosureState Clock Var))
    (keeps : ∀ s, Certified root s → s ∈ A) :
    (Subgraph.restrict (finiteTableau (Clock := Clock) X root) A).recognizes
      Generated.labels_finite σ P ↔ σ.Satisfies root ⟨0, le_rfl, σ.horizon_pos⟩ := by
  constructor
  · intro h
    exact finiteTableau_sound X root σ P (Subgraph.recognizes_lift _ _ _ σ P h)
  intro truth
  obtain ⟨p,hr,ha,hc,ht⟩ :=
    finiteTableau_accepting_allocation (Clock := Clock) X root ready σ P stable truth
  have hb := allStates_mono (B := A) (fun s h => keeps s h) p hc
  exact ⟨p, (Subgraph.run_iff _ _ p).2 ⟨hr,hb⟩,
    (Subgraph.accepting_iff _ _ p).2 ⟨ha,hb⟩, ht⟩

theorem sideBoundedTableau_complete (X : Set Var) (root : Formula Var) (ready : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (stable : σ.StablePartition root P)
    (truth : σ.Satisfies root ⟨0, le_rfl, σ.horizon_pos⟩) :
    (sideBoundedTableau (Clock := Clock) X root).recognizes Generated.labels_finite σ P := by
  exact (recognizes_of_keeps_certified X root ready σ P stable {s | SideBounds.Selected s}
    (fun _ h => h.1.1)).mpr truth

/-- The stronger completed-state restriction preserves recognition. -/
theorem sideBoundedTableau_recognizes_iff (X : Set Var) (root : Formula Var)
    (ready : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (stable : σ.StablePartition root P) :
    (sideBoundedTableau (Clock := Clock) X root).recognizes Generated.labels_finite σ P ↔
      σ.Satisfies root ⟨0,le_rfl,σ.horizon_pos⟩ := by
  refine ⟨?_, sideBoundedTableau_complete X root ready σ P stable⟩
  intro h
  exact finiteTableau_sound X root σ P (Subgraph.recognizes_lift _ _ Generated.labels_finite σ P h)

/-- No further edge deletion is performed. Every accepting witness in the
stronger restriction is retained with identical incoming labels. -/
theorem separate_recognizes_iff (X : Set Var) (root : Formula Var)
    (ready : root.MixedReady) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (stable : σ.StablePartition root P) :
    (Subgraph.restrict (finiteTableau (Clock := Clock) X root)
      {s | SideBounds.Separate s}).recognizes Generated.labels_finite σ P ↔
    (finiteTableau (Clock := Clock) X root).recognizes Generated.labels_finite σ P := by
  rw [recognizes_of_keeps_certified (Clock := Clock) X root ready σ P stable
    {s | SideBounds.Separate s} (fun _ h => h.1.1.separate)]
  exact ⟨fun h => Subgraph.recognizes_lift _ _ _ σ P
    (sideBoundedTableau_complete X root ready σ P stable h), finiteTableau_sound X root σ P⟩

/-- Completeness in Theorem 4.37. On the given fully stable partition, one
bounded accepting run has a satisfied trace for every initial clock valuation. -/
theorem finiteTableau_complete (X : Set Var) (root : Formula Var) (ready : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (stable : σ.StablePartition root P)
    (truth : σ.Satisfies root ⟨0, le_rfl, σ.horizon_pos⟩) :
    (finiteTableau (Clock := Clock) X root).recognizes Generated.labels_finite σ P := by
  exact Subgraph.recognizes_lift _ _ Generated.labels_finite σ P
    (sideBoundedTableau_complete X root ready σ P stable truth)

/-- One accepting run for every initial valuation, with all actual states
and their stored generators inside the formula's same fixed clock palette. -/
theorem finiteTableau_complete_with_allocation
    (X : Set Var) (root : Formula Var) (ready : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (stable : σ.StablePartition root P)
    (truth : σ.Satisfies root ⟨0, le_rfl, σ.horizon_pos⟩) :
    ∃ p : Path Clock (ClosureState Clock Var),
      p.run (finiteTableau X root) ∧ p.accepting (finiteTableau X root) ∧
      Subgraph.AllStates {s | s.form.allClocks ⊆
        ((finiteRootClocks (Clock := Clock) root : Finset Clock) : Set Clock) ∧
        (Section3.TransitionForm.ofState s.generator).allClocks ⊆
          ((finiteRootClocks (Clock := Clock) root : Finset Clock) : Set Clock)} p ∧
      ∀ α, (p.trace Generated.labels Generated.labels_finite).holds σ P α ⟨0, by omega⟩ := by
  obtain ⟨p, hr, ha, ht⟩ := finiteTableau_complete (Clock := Clock) X root ready σ P stable truth
  have all : ∀ q : Path Clock (ClosureState Clock Var), q.valid (finiteTableau X root) →
      Subgraph.AllStates {s | s.form.allClocks ⊆
        ((finiteRootClocks (Clock := Clock) root : Finset Clock) : Set Clock) ∧
        (Section3.TransitionForm.ofState s.generator).allClocks ⊆
          ((finiteRootClocks (Clock := Clock) root : Finset Clock) : Set Clock)} q := by
    intro q hq
    induction q with
    | last => exact finiteTableau_state_clock_support X root hq
    | step e s tail ih => exact ⟨finiteTableau_state_clock_support X root hq.1, ih hq.2.1⟩
  exact ⟨p, hr, ha, all p hr.1, ht⟩

/-- Recognition equivalence in Theorem 4.37 on a fully stable partition. -/
theorem finiteTableau_recognizes_iff (X : Set Var) (root : Formula Var)
    (ready : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (stable : σ.StablePartition root P) :
    (finiteTableau (Clock := Clock) X root).recognizes Generated.labels_finite σ P ↔
      σ.Satisfies root ⟨0,le_rfl,σ.horizon_pos⟩ :=
  ⟨finiteTableau_sound X root σ P, finiteTableau_complete X root ready σ P stable⟩

theorem joint_recognizes_iff (X : Set Var) (root : Formula Var)
    (ready : root.MixedReady) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (stable : σ.StablePartition root P) :
    (Subgraph.restrict (finiteTableau (Clock := Clock) X root)
      {s | SideBounds.Joint s.form.current}).recognizes Generated.labels_finite σ P ↔
    (finiteTableau (Clock := Clock) X root).recognizes Generated.labels_finite σ P :=
  (recognizes_of_keeps_certified X root ready σ P stable _
    (fun _ h => h.1.2)).trans
    (finiteTableau_recognizes_iff X root ready σ P stable).symm

theorem atMostOne_recognizes_iff (X : Set Var) (root : Formula Var)
    (ready : root.MixedReady) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (stable : σ.StablePartition root P) :
    (Subgraph.restrict (finiteTableau (Clock := Clock) X root)
      {s | SideBounds.AtMostOne s}).recognizes Generated.labels_finite σ P ↔
    (finiteTableau (Clock := Clock) X root).recognizes Generated.labels_finite σ P :=
  (recognizes_of_keeps_certified X root ready σ P stable _
    (fun _ h kind I φ hi => (h.1.2 kind I φ).trans_eq (SideBounds.unit_resolution I hi))).trans
    (finiteTableau_recognizes_iff X root ready σ P stable).symm

theorem certified_recognizes_iff (X : Set Var) (root : Formula Var)
    (ready : root.MixedReady) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (stable : σ.StablePartition root P) :
    (Subgraph.restrict (finiteTableau (Clock := Clock) X root)
      {s | Certified root s}).recognizes Generated.labels_finite σ P ↔
    (finiteTableau (Clock := Clock) X root).recognizes Generated.labels_finite σ P :=
  (recognizes_of_keeps_certified X root ready σ P stable _
    (fun _ h => h)).trans
    (finiteTableau_recognizes_iff X root ready σ P stable).symm

theorem finiteTableau_recognizes_normalized_input (X : Set Var) (root : Formula.NormalizedInput Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (stable : σ.StablePartition root.val P) :
    (finiteTableau (Clock := Clock) X root.val).recognizes Generated.labels_finite σ P ↔
      σ.Satisfies root.val ⟨0,le_rfl,σ.horizon_pos⟩ :=
  finiteTableau_recognizes_iff X root.val root.property.mixedReady σ P stable

end STLTableau.Section4.RawFiniteness
