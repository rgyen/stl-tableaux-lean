/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Closure.Catalogue.FaithfulContextualCatalogue
import STLTableaux.Tableau.Construction.GeneratorPath

/-! Free-clock support for paths in the contextual closure tableau. -/
namespace STLTableau.Section4.Generated
open Section3
variable {Clock Var : Type*} [DecidableEq Clock]

def freeSafeTableau (X : Set Var) (Xc : Set Clock) (S : Section3.StateForm Clock Var) :=
  tableau X Xc S (fun G F => ConcreteContextual.catalogue.IsClosure
    (Section3.TransitionForm.ofState G) F ∧ F.freeClocks ⊆ G.freeClocks)

theorem trace_freeClocks_subset_generator
    (X : Set Var) (Xc : Set Clock) (S : Section3.StateForm Clock Var)
    (p : Path Clock (ClosureState Clock Var))
    (hv : p.valid (freeSafeTableau X Xc S))
    (he : p.firstIncoming = p.firstState.incoming) :
    (p.trace labels labels_finite).freeClocks ⊆ p.firstState.generator.freeClocks := by
  induction p with
  | last e s =>
      have hf := hv.2
      change e = s.incoming at he
      subst e
      intro c hc
      apply hf
      rcases hc with hc | ⟨⟨l, hl, hcl⟩, hn⟩
      · exact Or.inl hc
      · exact Or.inr ⟨Or.inl ⟨l, hl.1, hcl⟩, hn⟩
  | step e s t ih =>
      have hEdge := hv.2.2.2.2
      have ht := ih hv.2.1 hEdge.2
      change e = s.incoming at he
      subst e
      intro c hc
      apply hv.1.2
      rcases hc with hc | ⟨hc, hn⟩
      · exact Or.inl hc
      · refine Or.inr ⟨?_, hn⟩
        rcases hc with ⟨l, hl, hcl⟩ | hc
        · exact Or.inl ⟨l, hl.1, hcl⟩
        · right
          have hn : s.form.nextPart = some t.firstState.generator := hEdge.1
          simpa only [hn] using ht hc

theorem valid_of_freeSafe_valid
    (X : Set Var) (Xc : Set Clock) (S : Section3.StateForm Clock Var)
    (p : Path Clock (ClosureState Clock Var))
    (hv : p.valid (freeSafeTableau X Xc S)) :
    p.valid (closureTableau ConcreteContextual.catalogue X Xc S) := by
  induction p with
  | last e s => exact hv.1
  | step e s t ih => exact ⟨hv.1.1, ih hv.2.1, hv.2.2.1.1, hv.2.2.2.1.1, hv.2.2.2.2⟩

end STLTableau.Section4.Generated
