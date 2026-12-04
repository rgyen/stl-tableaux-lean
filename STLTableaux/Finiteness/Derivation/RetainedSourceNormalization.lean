import STLTableaux.Finiteness.Derivation.DerivationNormalizationSoundness

/-! Backward assembly for an already constructed tail resolution. Retaining a
CURRENT source needs freshness from current resets only; next resets may reuse
its clocks legitimately. No complete resolver existence is assumed or proved. -/
namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

def retainedSource (p : Predicate Clock Var) (F : Section3.TransitionForm Clock Var) :
    Section3.TransitionForm Clock Var :=
  (Section3.TransitionForm.ofState (Section3.StateForm.ofLocal (.predicate p))).union F

 theorem retainedSource_compatible (p : Predicate Clock Var)
    (F : Section3.TransitionForm Clock Var)
    (hd : Disjoint F.current.resets.clocks
      (Section3.Judgement.freeClocks (.predicate p))) :
    (Section3.TransitionForm.ofState (Section3.StateForm.ofLocal (.predicate p))).UnionCompatible F := by
  apply Section3.TransitionForm.unionCompatible_of_captureFree
  · intro c a b ha
    cases ha
  · apply hd.mono_right
    intro c hc
    rcases hc.1 with ⟨l,hl,hfree⟩ | hfalse
    · have he : l = .predicate p := hl
      subst l
      exact hfree
    · exact False.elim hfalse
  · apply Set.disjoint_left.mpr
    rintro c ⟨a,ha⟩ _
    cases ha
  · intro N M hn
    cases hn
  · intro N M hn
    cases hn
  · intro N M hn
    cases hn

 theorem SafeNormalization.retain_source {H : MixedJ Clock Var}
    {F : Section3.TransitionForm Clock Var} (hH : SafeNormalization H F)
    (p : Predicate Clock Var) (hd : Disjoint F.current.resets.clocks
      (Section3.Judgement.freeClocks (.predicate p))) :
    SafeNormalization (.conj (.predicate p) H) (retainedSource p F) :=
  .conj (.predicate p) hH (retainedSource_compatible p F hd)

 theorem retainedSource_projection (p : Predicate Clock Var) (hp : ¬ p.IsAtomic)
    (F : Section3.TransitionForm Clock Var) :
    (retainedSource p F).atomicProjection = F.atomicProjection :=
  DerivationNormalization.projection_add_nonatomic p hp F

end STLTableau.Section4.Finiteness
