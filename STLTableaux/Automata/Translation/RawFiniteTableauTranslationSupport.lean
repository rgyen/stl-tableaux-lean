/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Correctness.RawFiniteTableau
import STLTableaux.Automata.Translation.CompletedTreeTranslationSupport
import STLTableaux.Automata.Translation.TableauAutomata

/-! The Section 5 translation reads the actual raw finite graph. The completed
reduction trees and automaton construction are unchanged. Literal minimality
preserves the normalized grammar and exclusion of current terminal labels. -/
namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace ConcreteMixed

theorem closure_normalizedReady [DecidableEq Clock]
    {anchor F : TransitionForm Clock Var}
    (hc : catalogue.IsClosure anchor F)
    (hnormalizedReady : anchor.NormalizedReady) : F.NormalizedReady := by
  have ha : SyntacticallySubsumed anchor
      (F.restrictLocals Local.NormalizedReady Local.NormalizedReady) :=
    hc.extension.restrictLocalsTarget _ _ hnormalizedReady.1
      (fun N M hn hm => hnormalizedReady.2 N hn)
  have hf : catalogue.IsClosed (F.restrictLocals Local.NormalizedReady Local.NormalizedReady) := by
    intro p hp
    have hpF : Local.predicate p ∈ F.current.locals := hp.1
    have hpr : p.NormalizedReady := hp.2
    rcases hc.closed p hpF with hnone | ⟨B,hB,hBF⟩
    · exact Or.inl hnone
    · have hnormalizedReadyB := branch_normalizedReady hB hpr
      exact Or.inr ⟨B,hB,hBF.restrictLocalsTarget _ _ hnormalizedReadyB.1
        (fun N M hn hm => hnormalizedReadyB.2 N hn)⟩
  have he := catalogue.minimal_restriction_eq hc Local.NormalizedReady Local.NormalizedReady ha hf
  rw [he]
  exact F.restrict_normalizedReady
end ConcreteMixed
end STLTableau.Section3

namespace STLTableau.Section4.RawFiniteness
open Section3 Finiteness
variable {Clock Var : Type*}
theorem raw_closure_no_terminal [DecidableEq Clock]
    {Φ U : Section3.TransitionForm Clock Var}
    (hc : ConcreteMixed.catalogue.IsClosure Φ U)
    (hΦ : Local.terminal ∉ Φ.current.locals) : Local.terminal ∉ U.current.locals := by
  let V : Section3.TransitionForm Clock Var :=
    { U with current := { U.current with
      locals := {l ∈ U.current.locals | l ≠ Local.terminal}
      locals_finite := U.current.locals_finite.subset (fun _ hl => hl.1) } }
  have hΦV : Section3.SyntacticallySubsumed Φ V := by
    refine ⟨⟨hc.extension.current.guards, hc.extension.current.resets, ?_⟩,
      hc.extension.outerFresh, hc.extension.next⟩
    intro l hl
    exact ⟨hc.extension.current.locals hl, fun he => hΦ (he ▸ hl)⟩
  have hVU : Section3.SyntacticallySubsumed V U := by
    have hr := Section3.SyntacticallySubsumed.refl U
    exact ⟨⟨hr.current.guards, hr.current.resets, fun _ hl => hl.1⟩,
      Set.disjoint_left.mpr (fun _ hc hd => hd.2 hc), hr.next⟩
  have hclosed : ConcreteMixed.catalogue.IsClosed V := by
    intro p hp
    rcases hc.closed p hp.1 with hn | ⟨B, hb, hs⟩
    · exact Or.inl hn
    · refine Or.inr ⟨B, hb, ⟨⟨hs.current.guards, hs.current.resets, ?_⟩,
        hs.outerFresh, hs.next⟩⟩
      intro l hl
      exact ⟨hs.current.locals hl, fun he => mixed_branch_no_terminal hb (he ▸ hl)⟩
  intro ht
  exact ((hc.minimal V hΦV hclosed hVU).current.locals ht).2 rfl
end STLTableau.Section4.RawFiniteness

namespace STLTableau.Section4.Finiteness.RawCompletedDerivation
open Section3 ResetTrimming
open CompletedDerivation (Tree)
variable {Clock Var : Type*} [DecidableEq Clock]
theorem Member.normalizedReady {N : Section3.StateForm Clock Var}
    {F : Section3.TransitionForm Clock Var} (h : Member N F)
    (ready : N.NormalizedReady) : F.NormalizedReady := by
  have hr : (Section3.TransitionForm.ofState N).NormalizedReady := by simpa using ready
  cases h with
  | original h _ => exact ConcreteMixed.closure_normalizedReady h hr
  | completed D hJ hH _ => exact
      hH.normalizedReady.mpr (Tree.normalizedReady D (hJ.normalizedReady.mp hr))

theorem Admitted.normalizedReady {N : Section3.StateForm Clock Var}
    {F : Section3.TransitionForm Clock Var} (h : Admitted N F)
    (ready : N.NormalizedReady) : F.NormalizedReady := by
  cases h with
  | original h hR => exact Member.normalizedReady (.original h hR) ready
  | replayed he hm ht =>
    rw [← ht]
    have eq := congrArg Section3.StateForm.locals he
    have ho := Member.normalizedReady hm (by
      intro l hl
      exact ready l (eq ▸ hl))
    refine ⟨ho.1, ?_⟩
    intro M hM
    obtain ⟨K, hk, rfl⟩ := Option.map_eq_some_iff.mp hM
    exact ho.2 K hk

theorem Member.noCurrentTerminal {N : Section3.StateForm Clock Var}
    {F : Section3.TransitionForm Clock Var} (h : Member N F)
    (hs : Local.terminal ∉ N.locals) : Local.terminal ∉ F.current.locals := by
  cases h with
  | original h _ => exact RawFiniteness.raw_closure_no_terminal h hs
  | completed D hJ hH _ =>
    exact (normalize_noCurrentTerminal _ hH.normalizes).mpr
      (Tree.noCurrentTerminal D ((normalize_noCurrentTerminal _ hJ.normalizes).mp hs))

theorem Admitted.noCurrentTerminal {N : Section3.StateForm Clock Var}
    {F : Section3.TransitionForm Clock Var} (h : Admitted N F)
    (hs : Local.terminal ∉ N.locals) : Local.terminal ∉ F.current.locals := by
  cases h with
  | original h hr => exact Member.noCurrentTerminal (.original h hr) hs
  | replayed he hm ht =>
    rw [← ht]
    have eq := congrArg Section3.StateForm.locals he
    have hstar := Member.noCurrentTerminal hm (fun h => hs (eq ▸ h))
    exact hstar

end STLTableau.Section4.Finiteness.RawCompletedDerivation

namespace STLTableau.Section4.RawFiniteness
open Section3 Finiteness
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]

section
variable (X : Set Var) (root : Formula Var)
local notation "T" => finiteTableau (Clock := Clock) X root

theorem finiteTableau_atom_subformula (q : (T).states) (a : AtomicProposition Var)
    (hm : Local.predicate (.plain (.atom a)) ∈ (T).label q.val) :
    Formula.IsSubformula (.atom a) root :=
  Finiteness.subformula_of_mem_rootPlainFormulas
    (FiniteInventory.atom_mem_plain_inventory _ _ a (q.property.2.1.1.1 hm.1))

/-- All guards, reset clocks, and atom arguments are covered by the finite inventory. -/
theorem finiteTableau_translationReady (hX : X.Finite)
    (vars : ∀ x ∈ rootVariables root, x ∈ X) : (T).TranslationReady := by
  have guard (q : ClosureState Clock Var) (hq : q ∈ (T).states)
      (g : Guard Clock) (hg : g ∈ q.incoming.guards) : g.clock ∈ (T).clocks :=
    FiniteInventory.guard_support (SharedSpare.table root) (hq.2.1.1.2.1 hg)
  have reset (q : ClosureState Clock Var) (hq : q ∈ (T).states) :
      q.incoming.resets.clocks ⊆ (T).clocks := by
    rintro c ⟨a, ha⟩
    exact FiniteInventory.reset_support (SharedSpare.table root) (hq.2.1.1.2.2 c a ha)
  refine ⟨finiteTableau_states_finite X root, hX, finiteTableau_clocks_finite X root,
    fun _ he => finiteTableau_edge_states X root he,
    fun _ hi => hi.2, fun _ hf => hf.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he g hg
    rw [finiteTableau_edge_incoming X root he] at hg
    exact guard e.2.2 (finiteTableau_edge_states X root he).2 g hg
  · intro e he g hg
    rw [he.1.2.2] at hg
    exact guard e.2 he.2 g hg
  · intro e he
    rw [finiteTableau_edge_incoming X root he]
    exact reset e.2.2 (finiteTableau_edge_states X root he).2
  · intro e he
    rw [he.1.2.2]
    exact reset e.2 he.2
  · intro q hq a ha i
    exact vars _ (atom_arguments_mem_rootVariables root a
      (FiniteInventory.atom_mem_plain_inventory _ _ a (hq.2.1.1.1 ha.1)) i)

theorem finiteTableau_initial_nonterminal
    {e : EdgeLabel Clock × ClosureState Clock Var} (h : e ∈ (T).initial) :
    Local.terminal ∉ (T).label e.2 := by
  have hn := h.1.2.1.noCurrentTerminal (by simp [plainInitialState, Section3.StateForm.ofLocal])
  exact fun ht => hn ht.1

theorem finiteTableau_edge_normalizedReady
    {e : ClosureState Clock Var × EdgeLabel Clock × ClosureState Clock Var}
    (h : e ∈ (T).edges) (hs : e.1.form.NormalizedReady) : e.2.2.form.NormalizedReady := by
  obtain ⟨M, hn, hM⟩ := finiteTableau_edge_input X root h
  exact hM.normalizedReady (hs.2 M hn)

end

theorem finiteTableau_initial_normalizedReady (X : Set Var) (root : Formula.NormalizedInput Var)
    {e : EdgeLabel Clock × ClosureState Clock Var}
    (h : e ∈ (finiteTableau (Clock := Clock) X root.val).initial) :
    e.2.form.NormalizedReady := by
  apply h.1.2.1.normalizedReady
  simpa only [plainInitialState, Section3.StateForm.normalizedReady_ofLocal, Local.NormalizedReady,
    Predicate.NormalizedReady, predicateNormalizedReady] using root.property

end STLTableau.Section4.RawFiniteness
