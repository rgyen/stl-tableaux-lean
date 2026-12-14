/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Correctness.PhysicalRecognition
import STLTableaux.Automata.Translation.RawFiniteTableauTranslationSupport

/-! The physical tableau reads and writes in different layouts. Prove
translation readiness and syntactic trace closure for every run, including
runs that were not selected by the completeness proof. -/
namespace STLTableau.Section4.Compact.HA
open Section3 Finiteness LocalResetSupport
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]
variable (X : Set Var) (root : Formula Var)
local notation "G" => graph (Clock := Clock) X root
local notation "V" => ClosureState Clock Var

theorem graph_atom_subformula (q : (G).states) (a : AtomicProposition Var)
    (hm : Local.predicate (.plain (.atom a)) ∈ (G).label q.val) :
    Formula.IsSubformula (.atom a) root :=
  Finiteness.subformula_of_mem_rootPlainFormulas
    (FiniteInventory.atom_mem_plain_inventory _ _ a (q.property.1.2.1.1.1 hm.1))

theorem graph_translationReady (hX : X.Finite)
    (vars : ∀ x ∈ rootVariables root, x ∈ X) : (G).TranslationReady := by
  have hf := graph_finite (Clock := Clock) X root
  refine ⟨hf.1, hX, hf.2.1, fun _ he => ⟨he.1, he.2.1⟩,
    fun _ hi => hi.1, fun _ hf => hf.2, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun e he => (actual_support X root e.2.2 e.2.1 (.inr ⟨e.1, he⟩)).1
  · exact fun e he => (actual_support X root e.2 e.1 (.inl he)).1
  · exact fun e he => (actual_support X root e.2.2 e.2.1 (.inr ⟨e.1, he⟩)).2
  · exact fun e he => (actual_support X root e.2 e.1 (.inl he)).2
  · intro q hq a ha i
    exact vars _ (atom_arguments_mem_rootVariables root a
      (FiniteInventory.atom_mem_plain_inventory _ _ a (hq.1.2.1.1.1 ha.1)) i)

theorem graph_initial_nonterminal {e : EdgeLabel Clock × V} (h : e ∈ (G).initial) :
    Local.terminal ∉ (G).label e.2 := by
  have ha := h.1.1.1.2
  rw [h.2.1] at ha
  exact fun ht => ha.noCurrentTerminal
    (by simp [plainInitialState, Section3.StateForm.ofLocal]) ht.1

theorem graph_edge_normalizedReady {e : V × EdgeLabel Clock × V}
    (h : e ∈ (G).edges) (hs : e.1.form.NormalizedReady) : e.2.2.form.NormalizedReady :=
  h.2.1.1.1.2.normalizedReady (hs.2 _ h.2.2.1)

theorem graph_initial_normalizedReady (r : Formula.NormalizedInput Var)
    {e : EdgeLabel Clock × V} (h : e ∈ (graph (Clock := Clock) X r.val).initial) :
    e.2.form.NormalizedReady := by
  apply h.1.1.1.2.normalizedReady
  rw [h.2.1]
  simpa only [plainInitialState, Section3.StateForm.normalizedReady_ofLocal, Local.NormalizedReady,
    Predicate.NormalizedReady, predicateNormalizedReady] using r.property

theorem graph_no_final_edge {q t : V} {l : EdgeLabel Clock}
    (hf : q ∈ (G).final) (he : (q, l, t) ∈ (G).edges) : False := by
  cases hf.1.symm.trans he.2.2.1

omit [DecidableEq Clock] [Infinite Clock] in
private theorem no_local_read {s : V} {x : Clock}
    (h : ∃ l ∈ Generated.labels s, x ∈ l.freeClocks) : False := by
  obtain ⟨l, hm, hx⟩ := h
  have ha := hm.2
  cases l with
  | terminal | marker => cases hx
  | predicate p => cases p with
    | plain => cases hx
    | upper | bounded => cases ha

/-- A guard is read from the input layout before any writes. -/
private theorem guard_read {s : V} (hs : safe X root s) {x : Clock}
    (hg : ∃ g ∈ (enter root s).guards, g.clock = x) :
    x ∈ layout root s.generator '' s.generator.freeClocks := by
  obtain ⟨_, ⟨g, hg, rfl⟩, rfl⟩ := hg
  exact ⟨g.clock, frees hs (.inl ⟨g, hg, rfl⟩), rfl⟩

/-- A free suffix read not covered by the current write must have the
same physical address in both layouts. -/
private theorem carry_read {s : V} {M : Section3.StateForm Clock Var} (hs : safe X root s)
    (hn : s.form.nextPart = some M) {x : Clock}
    (hx : x ∈ layout root M '' M.freeClocks) (unwritten : x ∉ (enter root s).resets.clocks) :
    x ∈ layout root s.generator '' s.generator.freeClocks := by
  obtain ⟨c, hc, rfl⟩ := hx
  have keep : c ∉ s.form.current.resets.clocks := by
    intro hr
    apply unwritten
    change layout root M c ∈ (outReset root s).clocks
    unfold outReset
    rw [hn]
    simp only [ClockResetSet.clocks_rename, restrictResets_clocks]
    exact ⟨c, ⟨hr, hc⟩, rfl⟩
  have hin : c ∈ s.generator.freeClocks := by
    apply frees hs
    refine .inr ⟨.inr ?_, keep⟩
    simp only [hn]
    exact hc
  exact ⟨c, hin, (hs.2.2 M hn).2 c hin hc⟩

theorem suffix_reads (p : Path Clock V) (hp : clean X root p) (ht : tagged (enter root) p) :
    (p.trace Generated.labels Generated.labels_finite).freeClocks ⊆
      layout root p.firstState.generator '' p.firstState.generator.freeClocks := by
  induction p with
  | last e s =>
    have eq : e = enter root s := ht
    subst e
    rintro x (hg | ⟨hl, _⟩)
    · exact guard_read X root hp hg
    · exact (no_local_read (s := s) hl).elim
  | step e s p ih =>
    have eq := ht.1
    subst e
    rintro x (hg | ⟨hl | hx, hw⟩)
    · exact guard_read X root hp.1 hg
    · exact (no_local_read (s := s) hl).elim
    · exact carry_read X root hp.1 hp.2.1 (ih hp.2.2 ht.2 hx) hw

theorem graph_trace_closed (p : Path Clock V) (hr : p.run G) :
    (p.trace Generated.labels Generated.labels_finite).freeClocks = ∅ := by
  obtain ⟨hp, ht⟩ := fromNew X root p hr.1 hr.2.2.2
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨c, hc, _⟩ := suffix_reads X root p hp ht hx
  rw [hr.2.2.1] at hc
  simp [plainInitialState, Section3.StateForm.ofLocal, Section3.StateForm.freeClocks,
    Section3.StateForm.guardClocks, Section3.StateForm.localClocks, Local.freeClocks,
    Local.toJudgement, Section3.Judgement.freeClocks] at hc

theorem graph_sound (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (h : (G).recognizes Generated.labels_finite σ P) :
    σ.Satisfies root ⟨0, le_rfl, σ.horizon_pos⟩ :=
  RawFiniteness.finiteTableau_sound X root σ P (recover X root σ P h)

end STLTableau.Section4.Compact.HA
