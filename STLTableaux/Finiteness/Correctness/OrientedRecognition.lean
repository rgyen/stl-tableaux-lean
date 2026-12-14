/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Correctness.OrientedTableau

/-! Recognition for the graph with deterministic right endpoints. The
completeness proof preserves literal input clocks along a single path
that works for every initial clock valuation. -/
namespace STLTableau.Section4.Orient
open Section3 Finiteness SharedSpare ResetTrimming
open scoped STL
local notation "S" => Section3.StateForm
local notation "Fml" => Section3.TransitionForm
noncomputable section
variable {Clock Var : Type*} [Infinite Clock] {root : Formula Var}

variable [DecidableEq Clock]
variable {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    {N : S Clock Var}

omit [DecidableEq Clock] [Infinite Clock] in
theorem composeS (N : S Clock Var) (e w : Equiv.Perm Clock) :
    N.rename (e.trans w) = (N.rename e).rename w := by
  apply Section3.StateForm.ext_components
  · simp only [Section3.StateForm.rename, Set.image_image]; rfl
  · rfl
  · simp only [Section3.StateForm.rename, Set.image_image]
    apply Set.image_congr
    intro l _
    cases l with
    | marker => rfl
    | terminal => rfl
    | predicate p => cases p <;> rfl

omit [DecidableEq Clock] [Infinite Clock] in
theorem composeF (G : Fml Clock Var) (e w : Equiv.Perm Clock) :
    renameTransition (e.trans w) G = renameTransition w (renameTransition e G) := by
  cases hn : G.nextPart <;> simp [renameTransition, composeS, hn]

theorem initFrame (O : InputOrigins σ P α k (plainInitialState (Clock := Clock) root)) :
    Frame root O ((Equiv.refl Clock).trans (rot (root := root) (fun _ => false))) := by
  obtain ⟨v, f, hs, hv, _⟩ := SharedSpare.initial O
  refine ⟨v, _, f, fun _ => false, hs, hv, ?_, rfl⟩
  intro x s r hr
  have hx := (f.domain x).mpr ⟨s, r, hr⟩
  have hnone :
      (Section3.TransitionForm.ofState (plainInitialState (Clock := Clock) root)).allClocks = ∅ :=
    (SafeNormalization.predicate (Predicate.plain root)).allClocks_eq_syntax
  rw [hnone] at hx
  exact False.elim hx

omit [Infinite Clock] [DecidableEq Clock] in
theorem agreeState (N : S Clock Var) {z w : Equiv.Perm Clock}
    (ha : ∀ c ∈ (Section3.TransitionForm.ofState N).allClocks, z c = w c) :
    N.rename z = N.rename w := by
  exact state_rename_congr N z w (by rwa [ofState_support] at ha)

def Inv (root : Formula Var) (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (N : S Clock Var) := Nonempty (InputOrigins σ P α k N) ∧
      StateFormulasBelow root N ∧ ∃ J, SafeNormalization J (.ofState N)

def Frames (root : Formula Var) (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (N : S Clock Var) (z : Equiv.Perm Clock) :=
    ∃ O : InputOrigins σ P α k N, Frame root O z

theorem extend (hI : Inv (P := P) root α k N)
    (incoming : Equiv.Perm Clock) (hp : Frames (P := P) root α k N incoming) :
    ∃ (F : Fml Clock Var) (_ : ResolvedCertificate N F) (z : Equiv.Perm Clock),
      (∀ c ∈ (Section3.TransitionForm.ofState N).allClocks, z c = incoming c) ∧ F.holds σ P α k ∧
      Good root ⟨trim (renameTransition z F), trimState (N.rename incoming)⟩ ∧
      ∀ M, F.nextPart = some M → ∀ hk : k.val < P.size,
        let α' := ClockResetSet.elapse (F.current.resets.apply α)
          (STLTableau.Judgement.duration P ⟨k.val, hk⟩)
        Inv (P := P) root α' ⟨k.val+1, by omega⟩ M ∧
        Frames (P := P) root α' ⟨k.val+1, by omega⟩ M z := by
  classical
  obtain ⟨o, v, inc, f, b, hs, vac, hr, rfl⟩ := hp
  have hleft : LeftOK f.role := fun c s h => hr c s 0 h
  have hGenerator := SharedSpare.state_within f.stateTyped (rootPlainFormulas root) inc hs.fit hleft
    (by intro φ h; exact subformula_mem_rootPlainFormulas (hI.2.1 (.predicate (.plain φ)) h))
  have hg : Section3.TransitionForm.ofState (N.rename inc) ∈ finiteRootInventory root :=
    ⟨hGenerator, by intro M hm; cases hm⟩
  by_cases hne : N.locals.Nonempty
  · obtain ⟨J, W, owned, H, Er, F, t, hnil, hi, _, facts, _, succ⟩ :=
      o.nonempty_selected_origin_step hne
    have hl := owned.local_mem_of_safe hi
    have hb := t.ledger_sources_below root hI.2.1 hi facts.1 facts.2.1
    obtain ⟨a, ha, hf, har⟩ := choose_slots f
    obtain ⟨e, he, hagree, hfresh⟩ := physical hb hi hl ha hf facts hs har
    let C : ResolvedCertificate N F := ⟨J, H, Er, t.realize, hi, facts.1, facts.2.1⟩
    have below := t.realize.normalized_formulas_below hi facts.1 root hI.2.1
    have ht := t.retrospective_transition_typed o root hb hi hl hnil facts
      f a (family_of ha) (inj_of ha) hf
    have ok := advance_left (T := t) hi hl facts hs har vac hleft
    let w := update t f a b e
    let z := e.trans (rot w)
    have same : ∀ c ∈ (Section3.TransitionForm.ofState N).allClocks, z c = (inc.trans (rot b)) c :=
      sameInput hs.fit hr hagree
    have hEq := agreeState N same
    refine ⟨F, C, z, same, facts.2.2.1, ?_, ?_⟩
    · rw [←hEq]
      constructor
      · refine ⟨w, renameTransition e F, N.rename inc, ?_, hg, ?_⟩
        · apply transition_within ht (rootPlainFormulas root) e he ok
          · intro φ hφ
            exact subformula_mem_rootPlainFormulas (below.1 (.predicate (.plain φ)) hφ)
          · intro φ' hn φ hφ
            exact subformula_mem_rootPlainFormulas (below.2 φ' hn (.predicate (.plain φ)) hφ)
        · unfold decode z
          rw [composeF, composeS, agreeState N hagree]
      · exact Or.inr ⟨N, J, H, Er, W, owned, _, _, t, F, z, hi, facts.1, facts.2.1,
          follows hb hi hl ha hf ok he b, allocated hb hi hl ha ok he w, rfl, rfl⟩
    · intro M hn hk
      obtain ⟨v', hv', _⟩ := t.exists_role_permutation o root hb hi hl f
        a (family_of ha) (inj_of ha) hf (rootSlot_clockAt_injective root)
      let g := t.successorSlotFrame o root hb hi hl hnil facts
        f a (family_of ha) (inj_of ha) hf v' hv' hn
      refine ⟨⟨succ hk M hn, below.2 M hn, facts.1.next_input hn⟩,
        o.successor_origins owned t hl hnil facts hk hn, v', e, g, w,
        preserve hb hi hl ha hf facts hs hnil hk hn g rfl he hagree hfresh,
        UnitCase.restore (f := f) hb hi hl ha facts hnil hk hn g rfl, ?_, rfl⟩
      intro c s r h
      exact regMap ok hi hr c s r ((retrospectiveRoleMap_iff root t hi f a c s r).2
        ((selectedNextRole_iff root t hi f a M c s r).1 h).2)
  · have hem : N.locals = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    obtain ⟨J, hJ⟩ := hI.2.2
    have hz := hJ.weight_zero_of_locals_empty hem
    let C : ResolvedCertificate N (.ofState N) :=
      ⟨J, J, J, PendingCompletionBase.resolve_zero J hz, hJ, hJ,
        PendingCompletionBase.erased_safe J hz hJ⟩
    refine ⟨.ofState N, C, inc.trans (rot b), fun _ _ => rfl,
      ⟨o.holds, trivial⟩, ?_, by intro M hm; cases hm⟩
    rw [rename_ofState, composeS]
    constructor
    · refine ⟨b, _, _, hg, hg, ?_⟩
      unfold decode
      rw [rename_ofState]
    · left
      constructor
      · change Local.rename _ '' (Local.rename _ '' N.locals) = ∅
        simp [hem]
      · simp [trim, Section3.TransitionForm.bodyFreeClocks, Section3.TransitionForm.ofState,
          trimState, LocalResetSupport.state]

section Proof
variable (X : Set Var) (root : Formula Var)
local notation "G" => graph (Clock := Clock) X root

theorem sound (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (h : (G).recognizes Generated.labels_finite σ P) :
    σ.Satisfies root ⟨0, le_rfl, σ.horizon_pos⟩ := by
  obtain ⟨p, hr, ha, ht⟩ := h
  have hv := forget X root p hr.1
  have hs : (base (Clock := Clock) X root).recognizes Generated.labels_finite σ P :=
    ⟨p, ⟨hv, hr.2.1⟩, ⟨hv, ha.2⟩, ht⟩
  exact RawFiniteness.simplifiedTableau_sound X _ root σ P
    (Subgraph.recognizes_lift _ _ _ σ P hs)

omit [Infinite Clock] [DecidableEq Clock] in
theorem init_eq (e : Equiv.Perm Clock) :
    trimState ((plainInitialState (Clock := Clock) root).rename e) = plainInitialState root := by
  classical
  have h : (plainInitialState (Clock := Clock) root).rename e = plainInitialState root := by
    simp [plainInitialState, rename_state_local, Local.rename, Predicate.rename]
  rw [h]
  refine Section3.StateForm.ext_components («S» := trimState (plainInitialState root))
    (T := plainInitialState root) rfl ?_ rfl
  apply (ClockResetSet.mk.injEq _ _ _ _).mpr
  funext c
  change (if c ∈ (plainInitialState (Clock := Clock) root).localClocks then
    (none : Option NNReal) else none) = none
  split <;> rfl

omit [Infinite Clock] [DecidableEq Clock] in
theorem initial_free : (plainInitialState (Clock := Clock) root).freeClocks = ∅ := by
  ext c
  simp [plainInitialState, Section3.StateForm.ofLocal, Section3.StateForm.freeClocks,
    Section3.StateForm.guardClocks, Section3.StateForm.localClocks, Local.freeClocks,
    Local.toJudgement, Section3.Judgement.freeClocks]

theorem complete (ready : root.MixedReady) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (stable : σ.StablePartition root P) (truth : σ.Satisfies root ⟨0, le_rfl, σ.horizon_pos⟩) :
    (G).recognizes Generated.labels_finite σ P := by
  classical
  let α : ClockValuation Clock := fun _ => 0
  let k : STLTableau.Judgement.Position P := ⟨0, by omega⟩
  have plain : Judgement.holds σ P α k (.predicate (.plain root)) := by
    change if h : 0 < P.size then _ else False
    simp only [dif_pos (Generated.partition_size_pos σ P)]
    intro t ht
    exact ((stable ⟨0, Generated.partition_size_pos σ P⟩).stable
      ⟨0, le_rfl, σ.horizon_pos⟩ t (Generated.zero_mem_first_interval σ P) ht).mp truth
  let o := plainInitialOrigins (Clock := Clock) root σ P α k ready plain stable
  let Q : Set Clock := ↑(palette root : Finset Clock)
  have hi : Inv (P := P) root α k (plainInitialState root) :=
    ⟨⟨o⟩, plain_formulas_below root, ⟨.predicate (.plain root), .predicate _⟩⟩
  have sem : ∀ (β : ClockValuation Clock) j N, Inv (P := P) root β j N →
      N.holds σ P β j ∧ N.EvaluatedInvariant σ P β j ∧ N.UnderlyingStable σ P ∧
      N.Ready ∧ RawClosure.separated N := by
    intro β j N hI
    obtain ⟨o'⟩ := hI.1
    exact ⟨o'.holds, o'.fullInvariant, o'.stable.current, o'.ready.1,
      by simpa only [RawClosure.separated, ← RawClosure.syntax_predicate_clocks]
        using o'.private_current⟩
  have h := RawFiniteness.path_of_local_extensions X Q σ P
    (Inv (P := P) root) (Frames (P := P) root) (Good root)
    sem (fun _ _ _ h => extend h) α α k (plainInitialState root) hi _
    ⟨o, initFrame o⟩ (fun _ _ => rfl)
  rw [init_eq] at h
  obtain ⟨p, hr, ha, ht, hg, link, start⟩ := h
  have hb : p.run (base X root) := (Subgraph.run_iff _ _ p).mpr ⟨hr, hg⟩
  have he : p.accepting (base X root) := (Subgraph.accepting_iff _ _ p).mpr ⟨ha, hg⟩
  have hv := valid X root p hb.1 link
  refine ⟨p, ⟨hv, hb.2, start⟩, ⟨hv, he.2⟩, ?_⟩
  have hp := RawPairedTableau.forget_run X Q (plainInitialState root)
    RawCompletedDerivation.Admitted p hr
  have hcl := JudgementTableau.fullTrace_closed_of_run X Q (plainInitialState root)
    RawCompletedDerivation.Admitted (fun _ _ h => h.free_subset)
    (JudgementTableau.forgetGenerator p) hp (initial_free root)
  have hc : (p.trace Generated.labels Generated.labels_finite).freeClocks = ∅ := by
    rw [← JudgementTableau.ordinary_trace_forward]
    exact Set.eq_empty_of_subset_empty (hcl ▸ ordinaryTrace_free_subset_fullTrace _)
  intro β
  exact ((p.trace Generated.labels Generated.labels_finite).holds_independent_of_initial_clocks
    σ P hc α β k).mp (Generated.atomic_trace_of_fullTrace p σ P α k ht)

theorem recognizes_iff (ready : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (stable : σ.StablePartition root P) :
    (G).recognizes Generated.labels_finite σ P ↔ σ.Satisfies root ⟨0, le_rfl, σ.horizon_pos⟩ :=
  ⟨sound X root σ P, complete X root ready σ P stable⟩

theorem same_recognition (ready : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (stable : σ.StablePartition root P) :
    (G).recognizes Generated.labels_finite σ P ↔
    (RawFiniteness.finiteTableau (Clock := Clock) X root).recognizes Generated.labels_finite σ P :=
  (recognizes_iff X root ready σ P stable).trans
    (RawFiniteness.finiteTableau_recognizes_iff X root ready σ P stable).symm

theorem recognizes_normalized_input (φ : Formula.NormalizedInput Var) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (stable : σ.StablePartition φ.val P) :
    (graph (Clock := Clock) X φ.val).recognizes Generated.labels_finite σ P ↔
      σ.Satisfies φ.val ⟨0, le_rfl, σ.horizon_pos⟩ :=
  recognizes_iff X φ.val φ.property.mixedReady σ P stable

end Proof

end
end STLTableau.Section4.Orient
