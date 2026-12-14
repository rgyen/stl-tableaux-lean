/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Correctness.RawFiniteTableau
import STLTableauxArchive.Finiteness.Banked.SelectedTypedExtension

/-! Compare with the graph of cf37273, before alternating the right endpoint.
The comparison fixes both the signal and partition. -/
namespace STLTableau.Section4.Finiteness.BankedGraph
open Section3 ResetTrimming
local notation "StateForm" => Section3.StateForm
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]

noncomputable def finiteRootClocks (root : Formula Var) : Finset Clock :=
  Banked.palette root

noncomputable def finiteRootInventory (root : Formula Var) :
    Set (Section3.TransitionForm Clock Var) :=
  let ts := Banked.table (Clock := Clock) root
  let locals := FiniteInventory.locals (Finiteness.rootPlainFormulas root) ts
  {F | FiniteInventory.TransitionWithin locals
    (FiniteInventory.guards ts) (FiniteInventory.resets ts) F}

noncomputable def finitePairInventory (root : Formula Var) : Set (ClosureState Clock Var) :=
  {s | s.form ∈ finiteRootInventory root ∧ .ofState s.generator ∈ finiteRootInventory root}

noncomputable def rawGraph (X : Set Var) (root : Formula Var) :
    Tableau Clock Var (ClosureState Clock Var) :=
  Subgraph.restrict (RawFiniteness.simplifiedTableau X
    ((finiteRootClocks root : Finset Clock) : Set Clock) root) (finitePairInventory root)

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

private theorem banked_path
    (X : Set Var) (root : Formula Var) (ready : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (plain : Judgement.holds σ P α k (.predicate (.plain root)))
    (stable : σ.StablePartition root P) :
    ∃ p : Path Clock (ClosureState Clock Var),
      p.run (rawGraph X root) ∧ p.accepting (rawGraph X root) ∧
      p.fullTrace.holds σ P α k := by
  classical
  let t := Banked.table (Clock := Clock) root
  let Q : Set Clock := (finiteRootClocks root : Finset Clock)
  let L := FiniteInventory.locals (Finiteness.rootPlainFormulas root) t
  let G := FiniteInventory.guards t
  let R := FiniteInventory.resets t
  let Inv := fun (β : ClockValuation Clock) (j : STLTableau.Judgement.Position P)
    (N : StateForm Clock Var) => Nonempty (InputOrigins σ P β j N) ∧
      Finiteness.StateFormulasBelow root N ∧ ∃ J, SafeNormalization J (.ofState N)
  let Frame := fun (_ : ClockValuation Clock) (_ : STLTableau.Judgement.Position P)
    (N : StateForm Clock Var) (e : Equiv.Perm Clock) => Banked.Packed root N e
  let O := plainInitialOrigins (Clock := Clock) root σ P α k ready plain stable
  have hi : Inv α k (plainInitialState root) :=
    ⟨⟨O⟩, Finiteness.plain_formulas_below root, ⟨.predicate (.plain root),.predicate _⟩⟩
  have hf : Frame α k (plainInitialState root) (Equiv.refl Clock) :=
    ⟨Equiv.refl Clock, plain_initial_slot_frame (Banked.virtual root) root (Equiv.refl Clock),
      fun _ _ _ h => by cases h⟩
  have hroot : trimState ((plainInitialState (Clock := Clock) root).rename (Equiv.refl Clock)) =
      plainInitialState root := by
    have he : (plainInitialState (Clock := Clock) root).rename (Equiv.refl Clock) =
        plainInitialState root := by
      simp [plainInitialState, rename_state_local, Local.rename, Predicate.rename]
    rw [he, trimState_plainInitial]
  have h := RawFiniteness.path_of_local_extensions X Q σ P Inv Frame
    (finitePairInventory root)
    ?_ ?_ α α k (plainInitialState root) hi
    (Equiv.refl Clock) hf (fun _ _ => rfl)
  · rw [hroot] at h
    obtain ⟨p,hr,ha,htrace,hgood,_,_⟩ := h
    exact ⟨p,(Subgraph.run_iff _ _ p).2 ⟨hr,hgood⟩,
      (Subgraph.accepting_iff _ _ p).2 ⟨ha,hgood⟩,htrace⟩
  · intro β j N hI
    obtain ⟨O'⟩ := hI.1
    exact ⟨O'.holds, O'.fullInvariant, O'.stable.current, O'.ready.1,
      by simpa only [RawClosure.separated, ← RawClosure.syntax_predicate_clocks]
        using O'.private_current⟩
  · intro β j N hI incoming hFr
    obtain ⟨O'⟩ := hI.1
    obtain ⟨v,frame,hfit⟩ := hFr
    have hGenerator : FiniteInventory.Within L G R (N.rename incoming) :=
      Banked.state_within frame.stateTyped (Finiteness.rootPlainFormulas root) incoming hfit
        (by
          intro φ hp
          exact Finiteness.subformula_mem_rootPlainFormulas (hI.2.1 (.predicate (.plain φ)) hp))
    have hGen : Section3.TransitionForm.ofState (trimState (N.rename incoming)) ∈
        finiteRootInventory root :=
      ⟨trimState_within hGenerator, by intro M hm; cases hm⟩
    by_cases hne : N.locals.Nonempty
    · obtain ⟨J,W,owned,H,Er,F,tree,hnil,hInput,_,hFacts,_,hSuccessor⟩ :=
        O'.nonempty_selected_origin_step hne
      have hLocal := owned.local_mem_of_safe hInput
      obtain ⟨C,e,hAgree,hF,hTyped,hNextFrame⟩ :=
        Banked.extend O' tree root hI.2.1 hInput hLocal hnil hFacts ⟨v,frame,hfit⟩
      refine ⟨F,C,e,hAgree,hF,⟨trim_within hTyped,hGen⟩,?_⟩
      intro M hn hj
      have hBelow := tree.realize.normalized_formulas_below hInput hFacts.1 root hI.2.1
      exact ⟨⟨hSuccessor hj M hn,hBelow.2 M hn,hFacts.1.next_input hn⟩,hNextFrame M hn⟩
    · have he : N.locals = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      obtain ⟨J,hJ⟩ := hI.2.2
      have hz := hJ.weight_zero_of_locals_empty he
      let C : ResolvedCertificate N (.ofState N) :=
        ⟨J, J, J, PendingCompletionBase.resolve_zero J hz, hJ, hJ,
          PendingCompletionBase.erased_safe J hz hJ⟩
      refine ⟨.ofState N,C,incoming,(fun _ _ => rfl),⟨O'.holds,trivial⟩,?_,?_⟩
      · rw [rename_ofState]
        exact ⟨trim_within ⟨hGenerator, by intro M hm; cases hm⟩,hGen⟩
      · intro M hm
        cases hm

open Banked in
omit [DecidableEq Clock] in
private theorem palette_exact (root : Formula Var) :
    (palette (Clock := Clock) root).card = Fintype.card (Name root) := by
  classical
  have eq : palette (Clock := Clock) root = Finset.univ.image (code root) := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨s,i⟩,_,rfl⟩ := Finset.mem_image.mp hx
      let j : ℕ := if s.2 then 2 else 0
      fin_cases i
      · exact Finset.mem_image.mpr ⟨.inl s.1,Finset.mem_univ _,rfl⟩
      · exact Finset.mem_image.mpr ⟨.inr ⟨s.1.1,index s.1 j⟩,Finset.mem_univ _,rfl⟩
      · exact Finset.mem_image.mpr ⟨.inr ⟨s.1.1,index s.1 (j+1)⟩,Finset.mem_univ _,rfl⟩
    · intro hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
      rcases y with s | ⟨u,n⟩
      · exact FiniteInventory.clockAt_mem (table root) (s,false) 0
      have hn := n.isLt
      have hs : 3 * (n.val / 4) < res u + 1 := by
        unfold rights at hn
        split at hn <;> omega
      let s : RootSlot root := ⟨u,⟨3 * (n.val / 4),hs⟩⟩
      have hb : bank s = n.val / 4 := by
        change 3 * (n.val / 4) / 3 = _
        omega
      have hw : n.val % 4 < width s := by
        unfold width
        rw [hb]
        change n.val % 4 < min 4 (rights (res u) - 4 * (n.val / 4))
        omega
      have he : index s (n.val % 4) = n := by
        apply Fin.ext
        change 4 * bank s + (n.val % 4) % width s = n.val
        rw [Nat.mod_eq_of_lt hw,hb]
        omega
      obtain ⟨b,i,_,hi⟩ := right_entry (Clock := Clock) s _ hw
      have h := FiniteInventory.clockAt_mem (table (Clock := Clock) root) (s,b) i
      rw [← hi,right,he] at h
      exact h
  rw [eq,Finset.card_image_of_injective _ (code root).injective,Finset.card_univ]

/-- Exact number of reserved physical names, counted once per bank. -/
theorem banked_count (X : Set Var) (root : Formula Var) :
    Nat.card ↥(rawGraph (Clock := Clock) X root).clocks =
      ∑ u ∈ rootTemporalSignatures root,
        (intervalResolution u.2.1 + 1 + Banked.rights (intervalResolution u.2.1)) := by
  classical
  change Nat.card ↥((finiteRootClocks root : Finset Clock) : Set Clock) = _
  rw [Nat.card_coe_set_eq,Set.ncard_coe_finset,finiteRootClocks,
    palette_exact,Fintype.card_sum,rootSlot_card]
  change _ + Fintype.card (Σ u : Banked.Sig root,
    Fin (Banked.rights (Banked.res u))) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  unfold Banked.res Banked.Sig
  rw [Finset.sum_coe_sort (rootTemporalSignatures root)
    (fun u => Banked.rights (temporalOriginCap u.2.1))]
  rw [← Finset.sum_add_distrib]
  rfl

/-- Exact saving against the graph of cf37273, including one saved left
name per signature at resolutions one and two. -/
theorem saved_names (X : Set Var) (root : Formula Var) :
    Nat.card ↥(rawGraph (Clock := Clock) X root).clocks =
      Nat.card ↥(RawFiniteness.finiteTableau (Clock := Clock) X root).clocks +
      ∑ u ∈ rootTemporalSignatures root,
        if intervalResolution u.2.1 < 3 then 1 else intervalResolution u.2.1 / 3 + 2 := by
  rw [banked_count, RawFiniteness.finiteTableau_clocks_exact, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro u _
  unfold Banked.rights
  split_ifs <;> omega

theorem old_to_new (X : Set Var) (root : Formula Var) (ready : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (stable : σ.StablePartition root P)
    (h : (rawGraph (Clock := Clock) X root).recognizes Generated.labels_finite σ P) :
    (RawFiniteness.finiteTableau (Clock := Clock) X root).recognizes Generated.labels_finite σ P :=
  RawFiniteness.finiteTableau_complete X root ready σ P stable
    (RawFiniteness.simplifiedTableau_sound X _ root σ P (Subgraph.recognizes_lift _ _ _ σ P h))

theorem same_recognition (X : Set Var) (root : Formula Var) (ready : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (stable : σ.StablePartition root P) :
    (RawFiniteness.finiteTableau (Clock := Clock) X root).recognizes Generated.labels_finite σ P ↔
      (rawGraph (Clock := Clock) X root).recognizes Generated.labels_finite σ P := by
  rw [RawFiniteness.finiteTableau_recognizes_iff X root ready σ P stable]
  refine ⟨?_, fun h => RawFiniteness.simplifiedTableau_sound X _ root σ P
    (Subgraph.recognizes_lift _ _ _ σ P h)⟩
  intro truth
  let α : ClockValuation Clock := fun _ => 0
  let k : STLTableau.Judgement.Position P := ⟨0,by omega⟩
  have plain : Judgement.holds σ P α k (.predicate (.plain root)) := by
    change if h : 0 < P.size then _ else False
    simp only [dif_pos (Generated.partition_size_pos σ P)]
    intro t ht
    exact ((stable ⟨0,Generated.partition_size_pos σ P⟩).stable
      ⟨0, le_rfl, σ.horizon_pos⟩ t (Generated.zero_mem_first_interval σ P) ht).mp truth
  obtain ⟨p,hr,ha,hs⟩ := banked_path X root ready σ P α k plain stable
  have closed : (p.trace Generated.labels Generated.labels_finite).freeClocks = ∅ := by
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
  exact ⟨p,hr,ha,fun β =>
    ((p.trace Generated.labels Generated.labels_finite).holds_independent_of_initial_clocks
      σ P closed α β k).1 (Generated.atomic_trace_of_fullTrace p σ P α k hs)⟩

#print axioms old_to_new
#print axioms same_recognition

run_elab do
  for name in #[``saved_names, ``old_to_new, ``same_recognition] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"

end STLTableau.Section4.Finiteness.BankedGraph
