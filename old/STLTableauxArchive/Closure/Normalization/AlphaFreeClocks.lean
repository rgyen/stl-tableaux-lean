import STLTableauxArchive.Closure.Normalization.FaithfulAlphaNormalization

namespace STLTableau.Section3
variable {Clock Var : Type*}

namespace StateForm

@[simp] theorem localClocks_alphaReset (S : StateForm Clock Var) (e : Equiv.Perm Clock) :
    (S.alphaReset e).localClocks = e '' S.localClocks := S.localClocks_rename e

theorem alphaReset_freeClocks (S : StateForm Clock Var) (e : Equiv.Perm Clock)
    (hfix : ∀ c ∈ S.localClocks \ S.resets.clocks, e c = c) :
    (S.alphaReset e).freeClocks = S.freeClocks := by
  have hi : e '' (S.localClocks \ S.resets.clocks) = S.localClocks \ S.resets.clocks := by
    ext c
    constructor
    · rintro ⟨x,hx,rfl⟩; simpa only [hfix x hx] using hx
    · intro hc; exact ⟨c,hc,hfix c hc⟩
  change S.guardClocks ∪ ((S.rename e).localClocks \ (S.resets.rename e).clocks) = _
  rw [localClocks_rename, ClockResetSet.clocks_rename, ← Set.image_sdiff e.injective, hi]
  rfl

end StateForm

namespace TransitionForm

theorem alphaNext_freeClocks (Φ : TransitionForm Clock Var) (e : Equiv.Perm Clock)
    (hfix : ∀ N, Φ.nextPart = some N →
      ∀ c ∈ N.localClocks \ N.resets.clocks, e c = c) :
    (Φ.alphaNext e).freeClocks = Φ.freeClocks := by
  cases hn : Φ.nextPart with
  | none => simp [alphaNext, freeClocks, bodyFreeClocks, hn]
  | some N => simp [alphaNext, freeClocks, bodyFreeClocks, hn,
      N.alphaReset_freeClocks e (hfix N hn)]

theorem alphaOuter_bodyFreeClocks (Φ : TransitionForm Clock Var) (e : Equiv.Perm Clock) :
    (Φ.alphaOuter e).bodyFreeClocks = e '' Φ.bodyFreeClocks := by
  cases hn : Φ.nextPart with
  | none => simp [alphaOuter,bodyFreeClocks,hn]
  | some N => simp [alphaOuter,bodyFreeClocks,hn,Set.image_union]

theorem alphaOuter_freeClocks (Φ : TransitionForm Clock Var) (e : Equiv.Perm Clock)
    (hfix : ∀ c ∈ Φ.bodyFreeClocks \ Φ.current.resets.clocks, e c = c) :
    (Φ.alphaOuter e).freeClocks = Φ.freeClocks := by
  have hi : e '' (Φ.bodyFreeClocks \ Φ.current.resets.clocks) =
      Φ.bodyFreeClocks \ Φ.current.resets.clocks := by
    ext c
    constructor
    · rintro ⟨x,hx,rfl⟩; simpa only [hfix x hx] using hx
    · intro hc; exact ⟨c,hc,hfix c hc⟩
  change Φ.current.guardClocks ∪
      ((Φ.alphaOuter e).bodyFreeClocks \ (Φ.current.resets.rename e).clocks) = _
  rw [alphaOuter_bodyFreeClocks,ClockResetSet.clocks_rename,← Set.image_sdiff e.injective,hi]
  rfl

theorem AlphaEquivalent.freeClocks {Φ Ψ : TransitionForm Clock Var} (h : AlphaEquivalent Φ Ψ) :
    Φ.freeClocks = Ψ.freeClocks := by
  induction h with
  | refl => rfl
  | outer Φ e hf => exact Φ.alphaOuter_freeClocks e hf
  | next Φ e hf => exact Φ.alphaNext_freeClocks e hf
  | symm h ih => exact ih.symm
  | trans h g ih ig => exact ih.trans ig

end TransitionForm

end STLTableau.Section3
