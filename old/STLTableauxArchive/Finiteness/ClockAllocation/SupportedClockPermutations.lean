import STLTableauxArchive.Finiteness.ClockAllocation.CompatibleClockNames
import STLTableaux.Finiteness.ClockAllocation.SupportedClockPermutations

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

/-- Extend only the current finite-support injection, never all historical names. -/
theorem supported_clock_permutation (U Q : Finset Clock) (f : U → Q)
    (hf : Function.Injective f) :
    ∃ e : Equiv.Perm Clock, ∀ u : U, e u.val = (f u).val := by
  classical
  exact Equiv.Perm.exists_extending_pair (fun u : U => u.val)
    (fun u => (f u).val) Subtype.val_injective (Subtype.val_injective.comp hf)

 theorem compatible_clock_permutations (U E : Nat → Finset Clock) (Q : Finset Clock)
    (hl : ∀ i, E i ⊆ U i) (hr : ∀ i, E i ⊆ U (i + 1))
    (hc : ∀ i, (U i).card ≤ Q.card) :
    ∃ e : Nat → Equiv.Perm Clock,
      (∀ i c, c ∈ U i → e i c ∈ Q) ∧
      ∀ i c, c ∈ E i → e i c = e (i + 1) c := by
  classical
  obtain ⟨a, ha, he⟩ := compatible_clock_names U E Q.card hl hr hc
  let q : Fin Q.card ≃ Q := by simpa using (Fintype.equivFin Q).symm
  have ext (i : Nat) : ∃ e : Equiv.Perm Clock,
      ∀ u : U i, e u.val = (q (a i u)).val :=
    supported_clock_permutation (U i) Q (fun u => q (a i u)) (q.injective.comp (ha i))
  choose e h using ext
  refine ⟨e, ?_, ?_⟩
  · intro i c hc
    rw [h i ⟨c,hc⟩]
    exact (q (a i ⟨c,hc⟩)).property
  · intro i c hc
    rw [h i ⟨c,hl i hc⟩, h (i+1) ⟨c,hr i hc⟩, he i ⟨c,hc⟩]

 theorem shared_state_rename (N : Section3.StateForm Clock Var) (E : Finset Clock)
    (e f : Equiv.Perm Clock) (hs : stateClockSupport N ⊆ (E : Set Clock))
    (he : ∀ c ∈ E, e c = f c) : N.rename e = N.rename f :=
  state_rename_congr N e f (fun c hc => he c (hs hc))

 theorem transition_rename_congr (S : Section3.TransitionForm Clock Var)
    (e f : Equiv.Perm Clock) (h : ∀ c ∈ S.allClocks, e c = f c) :
    renameTransition e S = renameTransition f S := by
  have hc := state_rename_congr S.current e f (fun c hc =>
    h c (by rw [transition_support_eq]; exact Or.inl hc))
  unfold renameTransition
  rw [hc]
  cases hn : S.nextPart with
  | none => rfl
  | some N =>
    have hN := state_rename_congr N e f (fun c hc =>
      h c (by rw [transition_support_eq, hn]; exact Or.inr hc))
    simp only [Option.map_some, hN]


end STLTableau.Section4.Finiteness
