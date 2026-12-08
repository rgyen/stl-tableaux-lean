import STLTableauxArchive.Closure.Catalogue.FaithfulContextualCatalogue
import STLTableauxArchive.Closure.FaithfulAlphaSubsumption

namespace STLTableau.Section3.ConcreteContextual
variable {Clock Var : Type*}

theorem ruleClosed_alphaNext [DecidableEq Clock]
    (Φ : TransitionForm Clock Var) (e : Equiv.Perm Clock)
    (hf : ∀ N, Φ.nextPart = some N →
      ∀ c ∈ N.localClocks \ N.resets.clocks, e c = c)
    (p : Predicate Clock Var) (hc : catalogue.RuleClosedFor Φ p) :
    catalogue.RuleClosedFor (Φ.alphaNext e) p := by
  rcases hc with hn | ⟨B, hb, hB⟩
  · exact Or.inl hn
  · obtain ⟨R, A, hR, ha, rfl⟩ := hb
    have hfA : ∀ N, A.nextPart = some N →
        ∀ c ∈ N.localClocks \ N.resets.clocks, e c = c :=
      hB.next_fix_of_subsumed e hf
    refine Or.inr ⟨(A.alphaNext e).underReset Φ.current.resets, ?_, ?_⟩
    · exact ⟨R, A.alphaNext e, hR, (TransitionForm.AlphaEquivalent.next A e hfA).trans ha, rfl⟩
    · exact hB.alphaNext e hf

theorem ruleClosed_alphaNext_iff [DecidableEq Clock]
    (Φ : TransitionForm Clock Var) (e : Equiv.Perm Clock)
    (hf : ∀ N, Φ.nextPart = some N →
      ∀ c ∈ N.localClocks \ N.resets.clocks, e c = c)
    (p : Predicate Clock Var) :
    catalogue.RuleClosedFor (Φ.alphaNext e) p ↔ catalogue.RuleClosedFor Φ p := by
  constructor
  · intro hc
    have hh := ruleClosed_alphaNext (Φ.alphaNext e) e.symm (Φ.alphaNext_fix_inverse e hf) p hc
    simpa only [TransitionForm.alphaNext_inverse] using hh
  · exact ruleClosed_alphaNext Φ e hf p

theorem rank_alphaNext [DecidableEq Clock]
    (Φ : TransitionForm Clock Var) (e : Equiv.Perm Clock)
    (hf : ∀ N, Φ.nextPart = some N →
      ∀ c ∈ N.localClocks \ N.resets.clocks, e c = c) :
    FaithfulClosure.rank catalogue (Φ.alphaNext e) = FaithfulClosure.rank catalogue Φ := by
  classical
  unfold FaithfulClosure.rank FaithfulClosure.openPredicates
  congr 1
  apply Finset.filter_congr
  intro p hp
  exact not_congr (ruleClosed_alphaNext_iff Φ e hf p)

end STLTableau.Section3.ConcreteContextual
