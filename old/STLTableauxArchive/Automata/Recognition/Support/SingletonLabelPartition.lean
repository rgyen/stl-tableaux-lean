import STLTableaux.Semantics.Partitions.SingletonBoundaryPartition
import STLTableaux.Automata.Recognition.NormalizedInputLabelSemantics
import STLTableauxArchive.Semantics.Partitions.SingletonMarkerAssignment
import STLTableauxArchive.Semantics.Partitions.RawBoundaryObservation

/-! Label satisfaction for the singleton/open-piece construction.
The selected states, raw atomic observations and marker compatibility remain
explicit premises. This does not assert that every execution supplies them. -/
namespace STLTableau.Section4.Finiteness
open Section3 IntervalPartition
variable {Clock Var State : Type*}

theorem labels_hold_on_singleton_partition
    (T : Tableau Clock Var State) (σ : FiniteSignal Var)
    {n : ℕ} (b : Fin (n + 1) → ℝ) (hb : Monotone b)
    (m : Fin (n + 1) → Marker) (hz : SingletonCompatible b m)
    (hfirst : m ⟨0, by omega⟩ = ●) (hlast : m ⟨n, by omega⟩ = ●)
    (hstart : b ⟨0, by omega⟩ = 0) (hend : b ⟨n, by omega⟩ = σ.horizon)
    (s : Fin n → State)
    (hready : ∀ i l, l ∈ T.label (s i) → l.NormalizedReady)
    (hn : ∀ i, Local.terminal ∉ T.label (s i))
    (hm : ∀ i mark, Local.marker mark ∈ T.label (s i) → m ⟨i.val, by omega⟩ = mark)
    (hright : ∀ i : Fin n, b ⟨i.val, by omega⟩ ≠ b ⟨i.val + 1, by omega⟩ →
      m ⟨i.val + 1, by omega⟩ = ●)
    (hatoms : ∀ i a, Local.predicate (.plain (.atom a)) ∈ T.label (s i) →
      ∀ t : σ.Time, t.val ∈ rawBoundaryPiece b i → a.Holds (σ.value t)) :
    ∃ P : IntervalPartition σ.domain, ∃ hsize : P.size = n,
      (∀ i : Fin n, P.interval ⟨i.val, by rw [hsize]; exact i.isLt⟩ = markedBoundaryPiece b m i) ∧
      (∀ i : Fin n, ∀ α : ClockValuation Clock, ∀ l ∈ T.label (s i),
        l.holds σ P α ⟨i.val, by rw [hsize]; omega⟩) := by
  let Q := ofSingletonBoundaries b hb m hz hfirst hlast
  let P : IntervalPartition σ.domain :=
    { Q with covers := by simpa only [hstart, hend, FiniteSignal.domain] using Q.covers }
  refine ⟨P, rfl, fun _ => rfl, ?_⟩
  intro i α
  apply (normalizedReady_labels_hold_iff T (s i) (hready i) σ P α
    ⟨i.val, by change i.val < n + 1; omega⟩ (by exact i.isLt)).mpr
  refine ⟨hn i, hm i, ?_⟩
  intro a ha t ht
  exact hatoms i a ha t (markedBoundaryPiece_subset_raw b m i (hright i) ht)

end STLTableau.Section4.Finiteness
