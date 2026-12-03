import STLTableaux.Finiteness.ClockAllocation.SelectedAlphaStep
import STLTableaux.Finiteness.Derivation.DerivationRelation

/-! Free-safe derivation certificates, supported permutations, and clock-support bounds. -/
namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock]

def FreeDerives (N : Section3.StateForm Clock Var) (F : Section3.TransitionForm Clock Var) : Prop :=
  Derives N F ∧ F.freeClocks ⊆ N.freeClocks

/-- Records a resolution and safe normalizations of its input, full output, and erased output. -/
structure ResolvedCertificate (N : Section3.StateForm Clock Var) (F : Section3.TransitionForm Clock Var) where
  input : MixedJ Clock Var
  full : MixedJ Clock Var
  erased : MixedJ Clock Var
  resolves : Resolve input full erased
  input_safe : SafeNormalization input (.ofState N)
  full_safe : SafeNormalization full F
  erased_safe : SafeNormalization erased F.atomicProjection

theorem ResolvedCertificate.freeDerives {N : Section3.StateForm Clock Var}
    {F : Section3.TransitionForm Clock Var} (C : ResolvedCertificate N F) : FreeDerives N F :=
  ⟨.resolved C.resolves C.input_safe C.full_safe C.erased_safe,
    selected_resolution_free_subset C.resolves C.input_safe C.full_safe⟩

theorem ResolvedCertificate.rename_freeDerives {N : Section3.StateForm Clock Var}
    {F : Section3.TransitionForm Clock Var} (C : ResolvedCertificate N F) (e : Equiv.Perm Clock) :
    FreeDerives (N.rename e) (renameTransition e F) := by
  exact (ResolvedCertificate.mk (renameJudgement e C.input) (renameJudgement e C.full)
    (renameJudgement e C.erased) (C.resolves.rename e)
    (by simpa only [rename_ofState] using C.input_safe.rename e)
    (C.full_safe.rename e)
    (by simpa only [rename_atomicProjection] using C.erased_safe.rename e)).freeDerives

omit [DecidableEq Clock] in
/-- Extend only the current finite interface, preserving its actual incoming
permutation; no injection on historical names is requested. -/
theorem extend_supported_permutation (E U Q : Finset Clock) (hEU : E ⊆ U)
    (hcard : U.card ≤ Q.card) (e0 : Equiv.Perm Clock)
    (h0 : ∀ c∈E,e0 c∈Q) :
    ∃ e : Equiv.Perm Clock, (∀ c∈U,e c∈Q) ∧ ∀ c∈E,e c=e0 c := by
  classical
  let q : Q ≃ Fin Q.card := by simpa using (Fintype.equivFin Q)
  let f : E → Fin Q.card := fun c=>q ⟨e0 c.val,h0 c.val c.property⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply e0.injective
    exact congrArg Subtype.val (q.injective h)
  obtain ⟨g,hg,he⟩ := extend_clock_names hEU hcard f hf
  obtain ⟨e,hh⟩ := supported_clock_permutation U Q (fun u=>q.symm (g u)) (q.symm.injective.comp hg)
  refine ⟨e,?_,?_⟩
  · intro c hc
    rw [hh ⟨c,hc⟩]
    exact (q.symm (g ⟨c,hc⟩)).property
  · intro c hc
    rw [hh ⟨c,hEU hc⟩,he ⟨c,hc⟩]
    exact congrArg Subtype.val (q.symm_apply_apply ⟨e0 c,h0 c hc⟩)

omit [DecidableEq Clock] in
theorem ofState_support (N : Section3.StateForm Clock Var) :
    (Section3.TransitionForm.ofState N).allClocks=stateClockSupport N := by
  rw [transition_support_eq]
  exact Set.union_empty _

omit [DecidableEq Clock] in
theorem next_whole_support {F : Section3.TransitionForm Clock Var}
    {M : Section3.StateForm Clock Var} (hn : F.nextPart=some M) :
    (Section3.TransitionForm.ofState M).allClocks ⊆ F.allClocks := by
  rw [ofState_support,transition_support_eq,hn]
  exact Set.subset_union_right

omit [DecidableEq Clock] in
theorem renamed_whole_support (e : Equiv.Perm Clock) (F : Section3.TransitionForm Clock Var) :
    (renameTransition e F).allClocks=e '' F.allClocks := by
  have hs (N : Section3.StateForm Clock Var) : stateClockSupport (N.rename e)=e '' stateClockSupport N := by
    unfold stateClockSupport
    rw [guardClocks_rename,Section3.StateForm.localClocks_rename]
    change e '' N.guardClocks ∪ e '' N.localClocks ∪ (N.resets.rename e).clocks = _
    rw [ClockResetSet.clocks_rename,Set.image_union,Set.image_union]
  rw [transition_support_eq,transition_support_eq]
  cases hn : F.nextPart <;> simp [renameTransition,hn,hs,Set.image_union]

omit [DecidableEq Clock] in
theorem local_rename_injective (e : Equiv.Perm Clock) :
    Function.Injective (fun l : Local Clock Var=>l.rename e) := by
  have inv (l : Local Clock Var) : (l.rename e).rename e.symm=l := by
    cases l with
    | terminal => rfl
    | marker => rfl
    | predicate p => cases p <;> simp [Local.rename,Predicate.rename]
  intro a b h
  exact (inv a).symm.trans ((congrArg (fun l=>l.rename e.symm) h).trans (inv b))

omit [DecidableEq Clock] in
theorem renamed_local_card (e : Equiv.Perm Clock) (F : Section3.TransitionForm Clock Var) :
    (renameTransition e F).current.locals_finite.toFinset.card=F.current.locals_finite.toFinset.card := by
  classical
  have hh : (renameTransition e F).current.locals_finite.toFinset=
      F.current.locals_finite.toFinset.image (fun l=>l.rename e) := by
    ext l
    simp only [Set.Finite.mem_toFinset,Finset.mem_image]
    rfl
  rw [hh,Finset.card_image_of_injective _ (local_rename_injective e)]



end STLTableau.Section4.Finiteness
