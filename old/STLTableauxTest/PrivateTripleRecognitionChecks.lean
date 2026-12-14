/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Correctness.RawFiniteTableau
import STLTableauxArchive.Finiteness.ClockAllocation.SelectedTypedExtension
import STLTableauxArchive.Finiteness.Inventory.PrivateTriples

/-! Compare the actual raw subgraph of bd33869 with the shared physical
palette, without assuming any relation between the names on their paths.
Only the private allocation path from bd33869 is reproduced here. -/
namespace STLTableau.Section4.Finiteness.PrivateTriples
open Section3 ResetTrimming
local notation "StateForm" => Section3.StateForm
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]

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

private theorem private_path
    (X : Set Var) (root : Formula Var) (ready : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (plain : Judgement.holds σ P α k (.predicate (.plain root)))
    (stable : σ.StablePartition root P) :
    ∃ p : Path Clock (ClosureState Clock Var),
      p.run (rawGraph X root) ∧ p.accepting (rawGraph X root) ∧
      p.fullTrace.holds σ P α k := by
  classical
  let t := rootSlotTriples (Clock := Clock) root
  let Q : Set Clock := (finiteRootClocks root : Finset Clock)
  let L := FiniteInventory.locals (Finiteness.rootPlainFormulas root) t
  let G := FiniteInventory.guards t
  let R := FiniteInventory.resets t
  let Inv := fun (β : ClockValuation Clock) (j : STLTableau.Judgement.Position P)
    (N : StateForm Clock Var) => Nonempty (InputOrigins σ P β j N) ∧
      Finiteness.StateFormulasBelow root N ∧ ∃ J, SafeNormalization J (.ofState N)
  let Frame := fun (_ : ClockValuation Clock) (_ : STLTableau.Judgement.Position P)
    (N : StateForm Clock Var) (e : Equiv.Perm Clock) => Nonempty (SlotFrame t N e)
  let O := plainInitialOrigins (Clock := Clock) root σ P α k ready plain stable
  have hi : Inv α k (plainInitialState root) :=
    ⟨⟨O⟩, Finiteness.plain_formulas_below root, ⟨.predicate (.plain root),.predicate _⟩⟩
  have hf : Frame α k (plainInitialState root) (Equiv.refl Clock) :=
    ⟨plain_initial_slot_frame t root (Equiv.refl Clock)⟩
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
    obtain ⟨frame⟩ := hFr
    have hGenerator : FiniteInventory.Within L G R (N.rename incoming) :=
      frame.stateTyped.rename_within (Finiteness.rootPlainFormulas root) incoming frame.realizes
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
        tree.exists_root_typed_extension O' root hI.2.1 hInput hLocal hnil hFacts frame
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
      ⟨0,le_rfl,σ.horizon_pos⟩ t (Generated.zero_mem_first_interval σ P) ht).mp truth
  obtain ⟨p,hr,ha,hs⟩ := private_path X root ready σ P α k plain stable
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

#print axioms same_recognition
end STLTableau.Section4.Finiteness.PrivateTriples
