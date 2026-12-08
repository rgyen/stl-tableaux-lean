import STLTableaux.Finiteness.Bounds.TruthPartitionIntervals
import STLTableaux.Finiteness.Bounds.RightClockAge

/-! Endpoint identification at the first false successor. These lemmas connect
consecutive uniformly true partition pieces to the literal right-zero reset.
The existing stable-partition bridge identifies these with signal truth intervals;
these lemmas do not
assert that an arbitrary tableau predicate has such a history. -/
namespace STLTableau.Section4.Finiteness.TruthPartitionIntervals
variable {Clock Var : Type*}

theorem sameTruthBlock_of_connected
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (θ : Formula Var)
    (i j : Fin P.size) (x y : σ.Time) (hx : x.val ∈ P.interval i) (hy : y.val ∈ P.interval j)
    (h : Connected (PieceTrue σ P θ) i j) : SameTruthBlock σ θ x y := by
  intro z hl hr
  have hzD : z.val ∈ σ.domain := z.property
  rw [← P.covers] at hzD
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hzD
  have hklo : min i.val j.val ≤ k.val := by
    by_contra hnot
    have hki : k < i := by omega
    have hkj : k < j := by omega
    have hlt := lt_min (point_lt_of_index_lt P hki hk hx) (point_lt_of_index_lt P hkj hk hy)
    exact (not_lt_of_ge hl) hlt
  have hkhi : k.val ≤ max i.val j.val := by
    by_contra hnot
    have hik : i < k := by omega
    have hjk : j < k := by omega
    have hlt := max_lt (point_lt_of_index_lt P hik hx hk) (point_lt_of_index_lt P hjk hy hk)
    exact (not_lt_of_ge hr) hlt
  exact h k hklo hkhi z hk

/-- The selected source is exactly the actual maximal uninterrupted truth
interval containing any one of its origins, not merely a set of true samples. -/
theorem source_iff_sameTruthBlock
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (θ : Formula Var)
    (hst : ∀ i, σ.Stable (P.interval i) θ) (b : TruthBlock σ P θ)
    (x : σ.Time) (hx : x ∈ source σ P θ b) (y : σ.Time) :
    y ∈ source σ P θ b ↔ SameTruthBlock σ θ x y := by
  obtain ⟨i,hi,hxi⟩ := hx
  constructor
  · rintro ⟨j,hj,hyj⟩
    exact sameTruthBlock_of_connected σ P θ i j x y hxi hyj
      (connected_trans hi (connected_symm hj))
  · intro hxy
    have hyD : y.val ∈ σ.domain := y.property
    rw [← P.covers] at hyD
    obtain ⟨j,hyj⟩ := Set.mem_iUnion.mp hyD
    exact ⟨j,connected_trans (connected_symm
      (connected_of_sameTruthBlock σ P θ hst i j x y hxi hyj hxy)) hi,hyj⟩

theorem truthBlockOf_contains (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (θ : Formula Var) (i : Fin P.size) (hi : PieceTrue σ P θ i)
    (x : σ.Time) (hx : x.val ∈ P.interval i) :
    x ∈ source σ P θ (truthBlockOf σ P θ i hi) :=
  ⟨i,blockOf_connected _ i hi,hx⟩

/-- A true origin selects an actual maximal truth interval containing its
entire partition piece. Only stability of θ on each piece is needed. -/
theorem exists_truthBlock_of_true_origin
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (θ : Formula Var)
    (hst : ∀ i, σ.Stable (P.interval i) θ) (i : Fin P.size)
    (x : σ.Time) (hx : x.val ∈ P.interval i) (ht : σ.Satisfies θ x) :
    ∃ b : TruthBlock σ P θ, ∀ y : σ.Time, y.val ∈ P.interval i → y ∈ source σ P θ b := by
  have hi := pieceTrue_of_mem σ P θ hst i x hx ht
  exact ⟨truthBlockOf σ P θ i hi,truthBlockOf_contains σ P θ i hi⟩

theorem blockOf_unique {n : ℕ} (p : Fin n → Prop) (i : Fin n) (hi : p i)
    (b : Block p) (h : Connected p i b.val) : blockOf p i hi = b :=
  end_unique _ _ (connected_trans (connected_symm (blockOf_connected p i hi)) h)

theorem blockOf_last_of_false_successor {n : ℕ} (p : Fin n → Prop)
    (i j : Fin n) (hi : p i) (hij : j.val = i.val + 1) (hj : ¬p j) :
    (blockOf p i hi).val = i := by
  have he : IsEnd p i := by
    refine ⟨hi, ?_⟩
    intro k hk
    have hkj : k = j := Fin.ext (by omega)
    simpa only [hkj] using hj
  have hb := blockOf_unique p i hi ⟨i,he⟩ (connected_refl i hi)
  exact congrArg Subtype.val hb

/-- A right-zero reset at the first false piece records exactly the maximal
uniformly true-piece block's endpoint, including zero-duration pieces.
Identifying this block with a maximal signal truth interval additionally uses
stability. Endpoint equality alone does not identify a block's origin. -/
theorem reset_endpoint_of_false_successor [DecidableEq Clock]
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (θ : Formula Var)
    (i : Fin P.size) (hn : i.val + 1 < P.size)
    (hi : PieceTrue σ P θ i)
    (hj : ¬PieceTrue σ P θ ⟨i.val+1,hn⟩)
    (d : Clock) (α : ClockValuation Clock) :
    RightClockAge.endpoint d (P.interval ⟨i.val+1,hn⟩).left
      ((ClockResetSet.singleton d 0).apply α) =
      endpoint σ P θ (truthBlockOf σ P θ i hi) := by
  have hb := blockOf_last_of_false_successor (PieceTrue σ P θ) i
    ⟨i.val+1,hn⟩ hi rfl hj
  change (P.interval ⟨i.val+1,hn⟩).left -
      (((ClockResetSet.singleton d 0).apply α d : NNReal) : ℝ) =
    (P.interval (blockOf (PieceTrue σ P θ) i hi).val).right
  rw [hb]
  simp only [ClockResetSet.apply,ClockResetSet.singleton,if_true,NNReal.coe_zero,sub_zero]
  exact (P.adjacent_right_eq_left i hn).symm

end STLTableau.Section4.Finiteness.TruthPartitionIntervals

namespace STLTableau.Section4.Finiteness.TruthPartitionIntervals
variable {Var : Type*}

theorem blockOf_eq_of_connected {n : ℕ} (p : Fin n → Prop) (i j : Fin n)
    (hi : p i) (hj : p j) (h : Connected p i j) : blockOf p i hi = blockOf p j hj :=
  blockOf_unique p i hi _ (connected_trans h (blockOf_connected p j hj))

theorem blockOf_adjacent {n : ℕ} (p : Fin n → Prop) (i j : Fin n)
    (hi : p i) (hj : p j) (hij : j.val=i.val+1) : blockOf p i hi = blockOf p j hj :=
  blockOf_eq_of_connected p i j hi hj (connected_adjacent hij hi hj)

theorem truthBlockOf_adjacent (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (θ : Formula Var) (i j : Fin P.size) (hi : PieceTrue σ P θ i) (hj : PieceTrue σ P θ j)
    (hij : j.val=i.val+1) : truthBlockOf σ P θ i hi = truthBlockOf σ P θ j hj :=
  blockOf_adjacent _ i j hi hj hij

theorem index_le_of_point_le {D : Set ℝ} (P : IntervalPartition D)
    {i j : Fin P.size} {x y : ℝ} (hx : x ∈ P.interval i) (hy : y ∈ P.interval j)
    (hxy : x ≤ y) : i ≤ j := by
  by_contra hnot
  have hji : j < i := lt_of_not_ge hnot
  exact (not_lt_of_ge hxy) (point_lt_of_index_lt P hji hy hx)

theorem source_nonempty (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (θ : Formula Var) (b : TruthBlock σ P θ) : (source σ P θ b).Nonempty := by
  obtain ⟨x,hx⟩ := piece_point σ P b.val
  exact ⟨x,b.val,connected_refl _ b.property.1,hx⟩

/-- A false point in an intervening piece prevents truth-block connection.
In particular this applies when that piece is just the single false endpoint;
no positive duration hypothesis on the separator is present. -/
theorem false_point_separates (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (θ : Formula Var) (i k j : Fin P.size) (hik : i < k) (hkj : k < j)
    (x z y : σ.Time) (hx : x.val ∈ P.interval i) (hz : z.val ∈ P.interval k)
    (hy : y.val ∈ P.interval j) (hf : ¬ σ.Satisfies θ z) :
    ¬ SameTruthBlock σ θ x y := by
  intro h
  have hxz := point_lt_of_index_lt P hik hx hz
  have hzy := point_lt_of_index_lt P hkj hz hy
  exact hf (h z ((min_le_left _ _).trans hxz.le) (hzy.le.trans (le_max_right _ _)))

end STLTableau.Section4.Finiteness.TruthPartitionIntervals
