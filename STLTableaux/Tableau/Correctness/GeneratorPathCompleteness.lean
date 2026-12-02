import STLTableaux.Closure.Catalogue.FaithfulContextualCatalogue
import STLTableaux.Tableau.Construction.GeneratorPath
import STLTableaux.Closure.Support.BranchFreeClocks

/-! Trace projection, free-clock support and the initial partition position for generator paths. -/
namespace STLTableau.Section4
open Section3
variable {Clock Var : Type*}

namespace Generated

/-- A satisfied full trace implies satisfaction of the trace, which keeps
only the atomic state labels and the incoming clock constraints and resets. -/
theorem atomic_trace_of_fullTrace
    (p : Path Clock (ClosureState Clock Var))
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hs : p.fullTrace.holds σ P α k) :
    (p.trace labels labels_finite).holds σ P α k := by
  change (p.trace (fun s => s.form.current.locals) (fun s => s.form.current.locals_finite)).holds σ P α k at hs
  induction p generalizing α k with
  | last e s =>
      exact ⟨hs.1, fun l hl => hs.2 l hl.1⟩
  | step e s t ih =>
      refine ⟨⟨hs.1.1, fun l hl => hs.1.2 l hl.1⟩, ?_⟩
      change _ ∧ (if hk : k.1 < P.size then _ else False) at hs
      by_cases hk : k.1 < P.size
      · simp only [dif_pos hk] at hs ⊢
        exact ih _ _ hs.2
      · simpa only [dif_neg hk] using hs.2

end Generated
end STLTableau.Section4

namespace STLTableau.Section4
open Section3
variable {Clock Var : Type*}
namespace Generated

variable [DecidableEq Clock]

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

end Generated
end STLTableau.Section4

namespace STLTableau.Section4
open Section3
variable {Clock Var : Type*}
namespace Generated

theorem partition_size_pos (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) :
    0 < P.size := by
  have hz : (0 : ℝ) ∈ σ.domain := ⟨le_rfl, σ.horizon_pos⟩
  rw [← P.covers] at hz
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  exact lt_of_le_of_lt (Nat.zero_le i.1) i.2

theorem zero_mem_first_interval (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) :
    (0 : ℝ) ∈ P.interval ⟨0,partition_size_pos σ P⟩ := by
  have hz : (0 : ℝ) ∈ σ.domain := ⟨le_rfl,σ.horizon_pos⟩
  rw [← P.covers] at hz
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
  by_cases hj0 : j.1 = 0
  · have he : j = ⟨0,partition_size_pos σ P⟩ := Fin.ext hj0
    change (0 : ℝ) ∈ P.interval j at hj
    simpa only [he] using hj
  · obtain ⟨x,hx⟩ := P.nonempty ⟨0,partition_size_pos σ P⟩
    have hxd : x ∈ σ.domain := by
      rw [← P.covers]
      exact Set.mem_iUnion.mpr ⟨⟨0,partition_size_pos σ P⟩,hx⟩
    have ho := P.ordered (i := ⟨0,partition_size_pos σ P⟩) (j := j)
      (by change 0 < j.1; omega)
    have hxr := MarkedInterval.le_right_of_mem hx
    have hjl := MarkedInterval.left_le_of_mem hj
    have he : x = 0 := by have := hxd.1; linarith
    change x ∈ P.interval ⟨0,partition_size_pos σ P⟩ at hx
    simpa only [he] using hx

end Generated
end STLTableau.Section4
