import STLTableaux.Finiteness.Derivation.Selection.SelectedPathOrigins
import STLTableaux.Finiteness.Bounds.RightClockContext
import STLTableaux.Finiteness.Bounds.ResolutionClockBudget
import STLTableaux.Closure.Correctness.NumericFromInvariant

/-! Bounds the number of two-clock predicates still tracking truth intervals
of a timed subformula. The invariant locates the endpoints of those intervals.
Used in the proof of Lemma 4.36. -/
namespace STLTableau.Section4.Finiteness
open Section3
open TruthPartitionIntervals Alternation
open scoped STL
variable {Clock Var : Type*} [DecidableEq Clock]

noncomputable instance boundedLocalFintype (N : Section3.StateForm Clock Var) : Fintype (BoundedLocal N) := by
  classical
  have hi : Function.Injective (Local.predicate : Predicate Clock Var → Local Clock Var) :=
    fun p q h => Local.predicate.inj h
  have hf : {p : Predicate Clock Var | Local.predicate p∈N.locals ∧ IsBoundedPredicate p}.Finite :=
    (N.locals_finite.preimage hi.injOn).subset (fun p hp => hp.1)
  exact hf.fintype

noncomputable def boundedFamily (N : Section3.StateForm Clock Var)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) : Finset (BoundedLocal N) := by
  classical
  exact Finset.univ.filter (fun q => ∃c d m r,q.val=.bounded c d m r kind I φ)

omit [DecidableEq Clock] in
@[simp] theorem mem_boundedFamily (N : Section3.StateForm Clock Var)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) (q : BoundedLocal N) :
    q∈boundedFamily N kind I φ ↔ ∃c d m r,q.val=.bounded c d m r kind I φ := by
  classical
  simp [boundedFamily]

omit [DecidableEq Clock] in
private theorem family_formula {N : Section3.StateForm Clock Var}
    {kind : TemporalKind} {I : TimeInterval} {φ : Formula Var} {q : BoundedLocal N}
    (hq : q∈boundedFamily N kind I φ) : q.val.formula=timedFormula kind I φ := by
  obtain ⟨c,d,m,r,he⟩ := (mem_boundedFamily _ _ _ _ _).1 hq
  rw [he]
  cases kind <;> rfl

namespace InputOrigins
variable {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    {N : Section3.StateForm Clock Var}

noncomputable def connectedFamily (O : InputOrigins σ P α k N)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) : Finset (BoundedLocal N) := by
  classical
  exact (boundedFamily N kind I φ).filter (fun q => originConnected σ P k q.val.formula (O.last q))

noncomputable def endedFamily (O : InputOrigins σ P α k N)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) : Finset (BoundedLocal N) := by
  classical
  exact (boundedFamily N kind I φ).filter (fun q => ¬originConnected σ P k q.val.formula (O.last q))

/-- At most one two-clock predicate for a timed subformula tracks the current truth interval. -/
theorem connectedFamily_card_le_one (O : InputOrigins σ P α k N)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) :
    (O.connectedFamily kind I φ).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro q hq r hr
  obtain ⟨hqFamily,hqConnect⟩ := Finset.mem_filter.mp hq
  obtain ⟨hrFamily,hrConnect⟩ := Finset.mem_filter.mp hr
  apply Subtype.ext
  exact O.eligible_unique_formula ⟨q,rfl,hqConnect⟩ ⟨r,rfl,hrConnect⟩
    ((family_formula hqFamily).trans (family_formula hrFamily).symm)

/-- The input's actual full invariant and ended-origin endpoint identify the
sliding endpoint window. The valuation includes the input reset map. -/
theorem endedFamily_endpoint_window (O : InputOrigins σ P α k N)
    (kind : TemporalKind) (I : BoundedTimeInterval) (φ : Formula Var)
    (hk : k.val<P.size) (q : BoundedLocal N) (hq : q∈O.endedFamily kind (.bounded I) φ) :
    let u := (P.interval ⟨k.val,hk⟩).left
    u-I.upper ≤ (P.interval (O.last q)).right ∧ (P.interval (O.last q)).right≤u := by
  classical
  obtain ⟨hFamily,hNotConnected⟩ := Finset.mem_filter.mp hq
  have hBefore := (O.classification q).resolve_left hNotConnected
  obtain ⟨c,d,m,r,hshape⟩ := (mem_boundedFamily _ _ _ _ _).1 hFamily
  have hp : Local.predicate (.bounded c d m r kind (.bounded I) φ)∈N.locals := hshape ▸ q.property.1
  have hWin := RightClockContext.state_bounded_endpoint_window N σ P α k hk c d m r kind I φ hp
    (N.numeric_of_invariant σ P α k O.fullInvariant)
  have hEnd := O.ended_endpoint q hk hBefore c d m r kind (.bounded I) φ hshape
  dsimp only at hWin
  rw [hEnd] at hWin
  exact hWin

variable {I : BoundedTimeInterval} {φ : Formula Var} {kind : TemporalKind}

/-- The residual scope is nonempty. A witness for it is still available at the input. -/
private theorem ended_eventually_witness (O : InputOrigins σ P α k N) (hk : k.val < P.size)
    (q : BoundedLocal N) (hq : q ∈ boundedFamily N .eventually (.bounded I) φ)
    (he : (O.last q).val < k.val) :
    ∃ w : σ.Time, σ.Satisfies φ w ∧ IntervalPredicate.InCurrentSuffix (P.interval ⟨k.val, hk⟩) w.val ∧
      w.val ≤ (P.interval (O.last q)).right + I.upper := by
  obtain ⟨c, d, m, r, hs⟩ := (mem_boundedFamily _ _ _ _ _).mp hq
  have hp : Local.predicate (.bounded c d m r .eventually (.bounded I) φ) ∈ N.locals :=
    hs ▸ q.property.1
  let J := P.interval ⟨k.val, hk⟩
  let β := N.resets.apply α
  let p : IntervalPredicate Clock Var := .bounded c d m r .eventually I φ
  have hi : STLTableau.Invariant σ P β k hk p := O.fullInvariant _ hp hk
  have hhold := O.holds.2 _ hp
  simp only [Local.holds, Local.toJudgement, Section3.Judgement.holds, dif_pos hk] at hhold
  have ht : σ.StablePartition p.formula P := O.stable.current _ ⟨_, hp, rfl⟩
  have hr := (predicate_iff_residual σ P β k hk p hi ht).mp hhold
  have hne : (IntervalPredicate.scope J β p).carrier.Nonempty := by
    apply (MarkedInterval.nonempty_iff _).mpr
    change J.left - (β c : ℝ) < J.left - (β d : ℝ) ∨
      (J.left - (β c : ℝ) = J.left - (β d : ℝ) ∧ (Marker.conj m r).Includes)
    rcases hi.2.1 with h | ⟨h, hinc⟩
    · left; linarith
    · exact Or.inr ⟨by linarith, hinc⟩
  obtain ⟨t, ht⟩ := hne
  obtain ⟨w, hw, hf, hp⟩ := hr t ht
  have hle : t ≤ J.left - (β d : ℝ) := MarkedInterval.le_right_of_mem ht
  have hd : J.left - (β d : ℝ) = (P.interval (O.last q)).right :=
    O.ended_endpoint q hk he c d m r .eventually (.bounded I) φ hs
  have hu : w.val - t ≤ I.upper := hw.2
  exact ⟨w,hp,hf,by linarith⟩

/-- Equality in the right clock age test requires a closed current left endpoint. -/
private theorem ended_always_boundary (O : InputOrigins σ P α k N) (hk : k.val < P.size)
    (q : BoundedLocal N) (hq : q ∈ boundedFamily N .always (.bounded I) φ)
    (he : (O.last q).val < k.val) :
    let J := P.interval ⟨k.val, hk⟩
    let e := (P.interval (O.last q)).right
    J.left ≤ e + I.upper ∧ (J.left = e + I.upper → J.leftBoundary.Includes) := by
  obtain ⟨c, d, m, r, hs⟩ := (mem_boundedFamily _ _ _ _ _).mp hq
  have hp : Local.predicate (.bounded c d m r .always (.bounded I) φ) ∈ N.locals :=
    hs ▸ q.property.1
  have hn := N.numeric_of_invariant σ P α k O.fullInvariant _ hp hk
  have hd := O.ended_endpoint q hk he c d m r .always (.bounded I) φ hs
  unfold RightClockAge.endpoint at hd
  dsimp only
  rcases hn.1.2 with h | ⟨h, hinc⟩
  · exact ⟨by linarith, by intro; linarith⟩
  · exact ⟨by linarith, fun _ => ((Marker.includes_conj _ _).mp hinc).1⟩

private def separatorTime (kind : TemporalKind) (I : BoundedTimeInterval) (e z : ℝ) : ℝ :=
  match kind with
  | .eventually => z + I.lower
  | .always => e + I.upper

private theorem separatorTime_bounds (O : InputOrigins σ P α k N) (hk : k.val < P.size)
    (q : BoundedLocal N) (hq : q ∈ boundedFamily N kind (.bounded I) φ)
    (he : (O.last q).val < k.val)
    (z : σ.Time) (hez : (P.interval (O.last q)).right ≤ z.val)
    (hz : ¬ σ.Satisfies (boundedTemporal kind I φ) z) :
    let J := P.interval ⟨k.val, hk⟩
    let e := (P.interval (O.last q)).right
    let v := separatorTime kind I e z.val
    (J.left ≤ v ∧ (J.left = v → J.leftBoundary.Includes)) ∧
    (∀ y : σ.Time, z.val < y.val → σ.Satisfies (boundedTemporal kind I φ) y →
      v < y.val + I.lower) := by
  dsimp only
  cases kind with
  | eventually =>
    obtain ⟨w, hw, hu, he'⟩ := ended_eventually_witness O hk q hq he
    replace hu : (P.interval ⟨k.val,hk⟩).left ≤ w.val := hu.elim le_of_lt (fun h => h.1.le)
    have hlt : w.val < z.val + I.lower := by
      by_contra h
      apply hz
      apply (σ.satisfies_eventually_iff _ _ _).2
      exact ⟨w, ⟨by change I.lower ≤ w.val - z.val; linarith,
        by change w.val - z.val ≤ I.upper; linarith⟩, hw⟩
    simp only [separatorTime]
    exact ⟨⟨by linarith, by intro; linarith⟩, fun y hy _ => by linarith⟩
  | always =>
    refine ⟨ended_always_boundary O hk q hq he, ?_⟩
    intro y hy hyt
    have hn : EventuallyAt (signalWitness σ (.neg φ)) I.lower I.upper z.val := by
      by_contra h
      exact hz ((always_iff_no_neg_witness σ I φ z).mpr h)
    obtain ⟨w, hw, hlo, hhi⟩ := hn
    have hwlt : w < y.val + I.lower := by
      by_contra h
      exact (always_iff_no_neg_witness σ I φ y).mp hyt ⟨w, hw, by linarith, by linarith⟩
    have htrue : PieceTrue σ P (boundedTemporal .always I φ) (O.last q) := by
      have hh := (O.is_end q).1
      obtain ⟨c, d, m, r, hs⟩ := (mem_boundedFamily _ _ _ _ _).mp hq
      rw [hs] at hh
      exact hh
    simp only [separatorTime]
    by_contra h
    obtain ⟨x, hx, hxw⟩ := piece_right_cofinal _ (P.nonempty (O.last q)) (w - I.upper) (by linarith)
    let t : σ.Time := ⟨x, piece_subset_domain σ P _ hx⟩
    have ht : t.val ≤ z.val := (MarkedInterval.le_right_of_mem hx).trans hez
    exact (always_iff_no_neg_witness σ I φ t).mp (htrue t hx)
      ⟨w, hw, by linarith, by change w ≤ x + I.upper; linarith⟩

private theorem separatorTime_gap (I : BoundedTimeInterval) (kind : TemporalKind)
    (x z y : σ.Time) (e f : ℝ) (hx : x.val < y.val) (hz : y.val < z.val)
    (hfy : y.val ≤ f) (hy : σ.Satisfies (boundedTemporal kind I φ) y)
    (ha : ¬ σ.Satisfies (boundedTemporal kind I φ) x)
    (hb : ¬ σ.Satisfies (boundedTemporal kind I φ) z)
    (hle : separatorTime kind I e x.val < y.val + I.lower) :
    I.upper - I.lower < separatorTime kind I f z.val - separatorTime kind I e x.val := by
  cases kind with
  | always => simp only [separatorTime] at *; linarith
  | eventually =>
    obtain ⟨w, hw, hl, hr⟩ := (eventuallyAt_iff_satisfaction σ I φ y).mpr hy
    have ha' : x.val + I.upper < w := by
      by_contra h
      exact ha ((eventuallyAt_iff_satisfaction σ I φ x).mp ⟨w, hw, by linarith, by linarith⟩)
    have hb' : w < z.val + I.lower := by
      by_contra h
      exact hb ((eventuallyAt_iff_satisfaction σ I φ z).mp ⟨w, hw, by linarith, by linarith⟩)
    simp only [separatorTime]
    linarith

private theorem upper_bound_at_left (J : MarkedInterval) (hne : J.carrier.Nonempty) (v a : ℝ)
    (h : ∀ x ∈ J.carrier, v < x + a) :
    v ≤ J.left + a ∧ (J.leftBoundary.Includes → v < J.left + a) := by
  refine ⟨?_, fun hc => h _ (J.left_mem hne hc)⟩
  obtain ⟨x, hx⟩ := hne
  by_contra hn
  obtain ⟨y, hy, hy'⟩ := exists_between (show J.left < v - a by linarith)
  have hyr : y < J.right := by linarith [h _ hx, MarkedInterval.le_right_of_mem hx]
  exact (not_lt_of_ge (by linarith : y + a ≤ v)) (h y ⟨Or.inl hy, Or.inl hyr⟩)

/-! If the next piece is true, move the separator window to the
right edge of the present piece. Retain open endpoints in the suffix. -/
open STLTableau.IntervalPredicate in
private theorem lower_edge (O : InputOrigins σ P α k N) (hk : k.val < P.size)
    (q : BoundedLocal N) (hq : q ∈ boundedFamily N kind (.bounded I) φ)
    (he : (O.last q).val < k.val)
    (z : σ.Time) (hez : (P.interval (O.last q)).right ≤ z.val)
    (hz : ¬ σ.Satisfies (boundedTemporal kind I φ) z) :
    (P.interval ⟨k.val,hk⟩).right ≤ separatorTime kind I (P.interval (O.last q)).right z.val := by
  let K : Fin P.size := ⟨k.val,hk⟩
  let J := P.interval K
  let e := (P.interval (O.last q)).right
  have hst : σ.StablePartition (boundedTemporal kind I φ) P :=
    O.stable.current _ ⟨_,q.property.1,((family_formula hq).trans (by cases kind <;> rfl)).symm⟩
  have hkey := (separatorTime_bounds O hk q hq he z hez hz).1
  by_contra! h
  cases kind with
  | eventually =>
    change J.right > z.val + I.lower at h
    obtain ⟨w,hw,hu,hb⟩ := ended_eventually_witness O hk q hq he
    have hlt : w.val < z.val + I.lower := by
      by_contra! ha
      exact hz ((σ.satisfies_eventually_iff _ _ _).2 ⟨w,⟨by change I.lower ≤ w.val - z.val; linarith,
        by change w.val - z.val ≤ I.upper; linarith⟩,hw⟩)
    have hl : J.left < z.val + I.lower := (show J.left ≤ w.val from hu.elim le_of_lt (fun h => h.1.le)).trans_lt hlt
    let v : σ.Time := ⟨z.val + I.lower,piece_subset_domain σ P K ⟨Or.inl hl,Or.inl h⟩⟩
    have hv := (hst K φ (.until_right (.refl φ)) w v ⟨hu,Or.inl (hlt.trans h)⟩
      ⟨Or.inl hl,Or.inl h⟩).mp hw
    exact hz ((σ.satisfies_eventually_iff _ _ _).2 ⟨v,⟨by change I.lower ≤ z.val+I.lower-z.val; linarith,
      by change z.val+I.lower-z.val ≤ I.upper; linarith [I.nonSingular]⟩,hv⟩)
  | always =>
    change e + I.upper < J.right at h
    obtain ⟨c,d,m,r,hs⟩ := (mem_boundedFamily _ _ _ _ _).mp hq
    have hp : Local.predicate (.bounded c d m r .always (.bounded I) φ) ∈ N.locals :=
      hs ▸ q.property.1
    let β := N.resets.apply α
    let p : IntervalPredicate Clock Var := .bounded c d m r .always I φ
    have hi : STLTableau.Invariant σ P β k hk p := O.fullInvariant _ hp hk
    have hh := O.holds.2 _ hp
    simp only [Local.holds,Local.toJudgement,Section3.Judgement.holds,dif_pos hk] at hh
    have hne : (alwaysRegion (scope J β p) I).carrier.Nonempty := by
      apply (MarkedInterval.nonempty_iff _).mpr
      change J.left - (β c : ℝ) + I.lower <[Marker.conj m r] J.left - (β d : ℝ) + I.upper
      rcases hi.2 with l | ⟨l,i⟩
      · left; linarith
      · exact Or.inr ⟨by linarith,i⟩
    obtain ⟨t,ht⟩ := hne
    have htl := always_safe J β c m I hi.1 rfl rfl ht
    have htr : t ≤ J.left - (β d : ℝ) + I.upper := MarkedInterval.le_right_of_mem ht
    have hed : J.left - (β d : ℝ) = e := O.ended_endpoint q hk he c d m r .always (.bounded I) φ hs
    rw [hed] at htr
    have htj : t ∈ J.carrier := ⟨htl,Or.inl (htr.trans_lt h)⟩
    let T : σ.Time := ⟨t,piece_subset_domain σ P K htj⟩
    let L := O.last q
    let M : Fin P.size := ⟨L.val+1, by dsimp [L];omega⟩
    have hme : (P.interval M).left = e := (P.adjacent_right_eq_left L M.isLt).symm
    have hm : ∃ x : σ.Time, x.val ∈ (P.interval M).carrier ∧ x.val + I.upper < J.right := by
      obtain ⟨x,hx⟩ := piece_point σ P M
      by_cases hx' : x.val + I.upper < J.right
      · exact ⟨x,hx,hx'⟩
      obtain ⟨y,hy,hy'⟩ := exists_between (show e < J.right - I.upper by linarith)
      have hym : y ∈ (P.interval M).carrier :=
        ⟨Or.inl (hme.symm ▸ hy),Or.inl (by linarith [MarkedInterval.le_right_of_mem hx])⟩
      exact ⟨⟨y,piece_subset_domain σ P M hym⟩,hym,by change y+I.upper < J.right; linarith⟩
    obtain ⟨x,hx,hx'⟩ := hm
    have hn : ¬ σ.Satisfies (boundedTemporal .always I φ) x := by
      intro hxT
      apply (O.is_end q).2 M rfl
      rw [family_formula hq]
      exact fun y hy => ((hst M).stable x y hx hy).mp hxT
    have hw : EventuallyAt (signalWitness σ (.neg φ)) I.lower I.upper x.val := by
      by_contra hn'
      exact hn ((always_iff_no_neg_witness σ I φ x).mpr hn')
    obtain ⟨w,⟨y,rfl,hy⟩,hw1,hw2⟩ := hw
    have hyl : e + I.upper ≤ y.val := by
      by_contra! he'
      obtain ⟨s,hs',hs''⟩ := piece_right_cofinal _ (P.nonempty L) (y.val-I.upper) (by change _ < e; linarith)
      let S : σ.Time := ⟨s,piece_subset_domain σ P L hs'⟩
      have htS : σ.Satisfies (boundedTemporal .always I φ) S := by
        have hh' := (O.is_end q).1
        rw [family_formula hq] at hh'
        exact hh' S hs'
      have hsx : s ≤ x.val := (MarkedInterval.le_right_of_mem hs').trans
        (hme.symm.le.trans (MarkedInterval.left_le_of_mem hx))
      exact (always_iff_no_neg_witness σ I φ S).mp htS ⟨y.val,⟨y,rfl,hy⟩,
        by change s + I.lower ≤ y.val; linarith,by change y.val ≤ s + I.upper; linarith⟩
    have hyj : y.val ∈ J.carrier := by
      refine ⟨?_,Or.inl (hw2.trans_lt hx')⟩
      rcases hkey with ⟨hu,hc⟩
      change J.left ≤ e + I.upper at hu
      rcases hu.eq_or_lt with h'|h'
      · rcases hyl.eq_or_lt with h''|h''
        · exact Or.inr ⟨h'.trans h'',hc h'⟩
        · exact Or.inl (by linarith)
      · exact Or.inl (h'.trans_le hyl)
    exact hy ((hst K φ (.neg (.until_right (.neg (.refl φ)))) T y htj hyj).mp (hh T ht))

theorem count_before_next_true (O : InputOrigins σ P α k N)
    (kind : TemporalKind) (I : BoundedTimeInterval) (φ : Formula Var)
    (hk : k.val < P.size) (L : Fin P.size) (hadj : L.val = k.val + 1) (hr : 2 ≤ intervalResolution (.bounded I))
    (htL : PieceTrue σ P (boundedTemporal kind I φ) L)
    (A : Finset (BoundedLocal N)) (hm : A ⊆ boundedFamily N kind (.bounded I) φ)
    (hb : ∀ q ∈ A, (O.last q).val < k.val) :
    A.card + 1 ≤ intervalResolution (.bounded I) := by
  classical
  let K : Fin P.size := ⟨k.val, hk⟩
  let J := P.interval K
  let θ := boundedTemporal kind I φ
  have hf : ∀ q ∈ A, q.val.formula = θ := by
    intro q hq
    exact (family_formula (hm hq)).trans (by cases kind <;> rfl)
  by_cases hA : A.card = 0
  · change A.card + 1 ≤ _
    rw [hA]
    exact interval_resolution_pos _
  let n := A.card - 1
  let T := A.image O.last
  have hcard : T.card = A.card :=
    Finset.card_image_of_injOn (fun q hq r hr h =>
      O.injective_per_formula q r ((hf q hq).trans (hf r hr).symm) h)
  have hc : T.card = n + 1 := by dsimp [n]; omega
  let f := T.orderIsoOfFin hc
  let idx (i : ℕ) : Fin (n + 1) := ⟨i % (n + 1), Nat.mod_lt _ (by omega)⟩
  let t (i : ℕ) : Fin P.size := (f (idx i)).val
  have mono : ∀ i j : ℕ, i < j → j ≤ n → t i < t j := by
    intro i j hij hj
    apply f.strictMono
    change i % (n + 1) < j % (n + 1)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact hij
  have ht (i : ℕ) : ∃ q ∈ A, O.last q = t i :=
    Finset.mem_image.mp (f (idx i)).property
  have hEnd (i : ℕ) : IsEnd (PieceTrue σ P θ) (t i) := by
    obtain ⟨q, hq, he⟩ := ht i
    rw [←he, ←hf q hq]
    exact O.is_end q
  have hbefore (i : ℕ) : t i < K := by
    obtain ⟨q, hq, he⟩ := ht i
    rw [←he]; exact hb q hq
  -- The piece immediately after each earlier block contains a false point.
  have sep (i : ℕ) : ∃ z : σ.Time, i ≤ n →
      ¬ σ.Satisfies θ z ∧ (P.interval (t i)).right ≤ z.val ∧
      (∀ j : Fin P.size, t i < j → PieceTrue σ P θ j →
        ∀ y ∈ (P.interval j).carrier, z.val < y) := by
    by_cases hi : i ≤ n
    · let j : Fin P.size := ⟨(t i).val + 1, by have := hbefore i; omega⟩
      have hn := (hEnd i).2 j rfl
      unfold PieceTrue at hn
      push Not at hn
      obtain ⟨z, hz, hn⟩ := hn
      have hij : t i < j := Nat.lt_succ_self _
      refine ⟨z, fun _ => ⟨hn, (P.ordered hij).trans (MarkedInterval.left_le_of_mem hz), ?_⟩⟩
      intro l hil htl y hy
      have hjl : j < l := by
        have hne : j ≠ l := fun h => hn ((h.symm ▸ htl : PieceTrue σ P θ j) z hz)
        have hval : j.val = (t i).val + 1 := rfl
        omega
      exact point_lt_of_index_lt P hjl hz hy
    · obtain ⟨x, _⟩ := piece_point σ P K
      exact ⟨x, fun h => False.elim (hi h)⟩
  choose z hz using sep
  let v (i : ℕ) := separatorTime kind I (P.interval (t i)).right (z i).val
  have hkey (i : ℕ) (hi : i ≤ n) :
      (J.left ≤ v i ∧ (J.left = v i → J.leftBoundary.Includes)) ∧
      (∀ y : σ.Time, (z i).val < y.val → σ.Satisfies θ y → v i < y.val + I.lower) := by
    obtain ⟨q, hq, he⟩ := ht i
    have hb : t i < K := hbefore i
    have h := separatorTime_bounds O hk q (hm hq) (by rw [he]; exact hb) (z i)
      (by rw [he]; exact (hz i hi).2.1) (hz i hi).1
    rw [he] at h
    exact h
  have hg : ∀ i < n, I.upper - I.lower < v (i + 1) - v i := by
    intro i hi
    obtain ⟨y, hy⟩ := piece_point σ P (t (i + 1))
    have hyt := (hEnd (i + 1)).1 y hy
    have hx := (hz i hi.le).2.2 _ (mono i (i + 1) (by omega) (by omega)) (hEnd _).1 y.val hy
    have hzy : y.val < (z (i + 1)).val := by
      have hle := (MarkedInterval.le_right_of_mem hy).trans (hz (i + 1) hi).2.1
      exact hle.lt_of_ne (fun h => (hz (i + 1) hi).1 ((Subtype.ext h : y = z (i + 1)) ▸ hyt))
    exact separatorTime_gap (φ := φ) I kind _ _ _ _ _ hx hzy (MarkedInterval.le_right_of_mem hy)
      hyt (hz i hi.le).1 (hz (i + 1) hi).1 ((hkey i hi.le).2 y hx hyt)

  have hKL : K < L := by change k.val < L.val; omega
  have hh : ∀ y ∈ (P.interval L).carrier, v n < y + I.lower := by
    intro y hy
    let x : σ.Time := ⟨y, piece_subset_domain σ P L hy⟩
    exact (hkey n le_rfl).2 x ((hz n le_rfl).2.2 L ((hbefore n).trans hKL) htL y hy) (htL x hy)
  have lo : J.right ≤ v 0 := by
    obtain ⟨q,hq,he⟩ := ht 0
    have hb : t 0 < K := hbefore 0
    have h := lower_edge O hk q (hm hq) (by rw [he];exact hb) (z 0)
      (by rw [he];exact (hz 0 (by omega)).2.1) (hz 0 (by omega)).1
    rw [he] at h
    exact h
  have he : (P.interval L).left = J.right := by
    have h : K.val + 1 < P.size := by omega
    have hl : L = ⟨K.val+1,h⟩ := Fin.ext hadj
    rw [hl]; exact (P.adjacent_right_eq_left K h).symm
  have hi := (upper_bound_at_left _ (P.nonempty L) _ _ hh).1
  rw [he] at hi
  by_cases hn : n = 0
  · omega
  have span : (n : ℝ) * (I.upper - I.lower) < v n - v 0 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have g := span_of_gaps v (I.upper - I.lower) j (fun i h => (hg i (by omega)).le)
    have last := hg j (by omega)
    rw [hj]
    push_cast
    linarith
  have hl : n + 1 < ⌈I.upper / (I.upper-I.lower)⌉₊ := by
    apply Nat.lt_ceil.mpr
    apply (lt_div_iff₀ (sub_pos.mpr I.nonSingular)).mpr
    push_cast
    linarith
  change A.card + 1 ≤ ⌈I.upper / (I.upper-I.lower)⌉₊
  omega

theorem false_to_true (O : InputOrigins σ P α k N)
    (kind : TemporalKind) (I : BoundedTimeInterval) (φ : Formula Var)
    (hk : k.val < P.size) (L : Fin P.size) (hadj : L.val = k.val + 1)
    (hr : 2 ≤ intervalResolution (.bounded I))
    (hfalse : ¬ PieceTrue σ P (boundedTemporal kind I φ) ⟨k.val,hk⟩)
    (htL : PieceTrue σ P (boundedTemporal kind I φ) L) :
    (boundedFamily N kind (.bounded I) φ).card + 1 ≤ intervalResolution (.bounded I) := by
  apply count_before_next_true O kind I φ hk L hadj hr htL _ (Finset.Subset.refl _)
  intro q hq
  rcases O.classification q with ⟨_,hc⟩|h
  · apply False.elim
    apply hfalse
    have hq' := connected_left hc
    rw [family_formula hq] at hq'
    cases kind <;> exact hq'
  · exact h

private theorem count_of_separator_gaps (a b u : ℝ) (hab : a < b) (n : ℕ) (v : ℕ → ℝ)
    (hg : ∀ i < n, b - a ≤ v (i + 1) - v i)
    (C : Prop) (lo : u ≤ v 0 ∧ (u = v 0 → C))
    (hi : v n ≤ u + a ∧ (C → v n < u + a)) :
    n + 2 ≤ ⌈b / (b - a)⌉₊ := by
  have h := span_of_gaps v (b - a) n hg
  have hlt : v n - v 0 < a := by
    rcases lo.1.eq_or_lt with he | he
    · linarith [hi.2 (lo.2 he)]
    · linarith [hi.1]
  have h' : n + 1 < ⌈b / (b - a)⌉₊ := by
    apply Nat.lt_ceil.mpr
    apply (lt_div_iff₀ (by linarith : 0 < b - a)).mpr
    push_cast
    nlinarith
  omega

/-- Count tracked origins strictly before a later true piece L, including
one place for L itself. L can be the last tracked block or the current piece. -/
private theorem count_before_true (O : InputOrigins σ P α k N)
    (kind : TemporalKind) (I : BoundedTimeInterval) (φ : Formula Var)
    (hk : k.val < P.size) (L : Fin P.size) (hle : L ≤ ⟨k.val,hk⟩)
    (htL : PieceTrue σ P (boundedTemporal kind I φ) L)
    (A : Finset (BoundedLocal N)) (hm : A ⊆ boundedFamily N kind (.bounded I) φ)
    (hb : ∀ q ∈ A, O.last q < L) :
    A.card + 1 ≤ intervalResolution (.bounded I) := by
  classical
  let K : Fin P.size := ⟨k.val, hk⟩
  let J := P.interval K
  let θ := boundedTemporal kind I φ
  have hf : ∀ q ∈ A, q.val.formula = θ := by
    intro q hq
    exact (family_formula (hm hq)).trans (by cases kind <;> rfl)
  by_cases hA : A.card = 0
  · change A.card + 1 ≤ _
    rw [hA]
    exact interval_resolution_pos _
  let n := A.card - 1
  let T := A.image O.last
  have hcard : T.card = A.card :=
    Finset.card_image_of_injOn (fun q hq r hr h =>
      O.injective_per_formula q r ((hf q hq).trans (hf r hr).symm) h)
  have hc : T.card = n + 1 := by dsimp [n]; omega
  let f := T.orderIsoOfFin hc
  let idx (i : ℕ) : Fin (n + 1) := ⟨i % (n + 1), Nat.mod_lt _ (by omega)⟩
  let t (i : ℕ) : Fin P.size := (f (idx i)).val
  have mono : ∀ i j : ℕ, i < j → j ≤ n → t i < t j := by
    intro i j hij hj
    apply f.strictMono
    change i % (n + 1) < j % (n + 1)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact hij
  have ht (i : ℕ) : ∃ q ∈ A, O.last q = t i :=
    Finset.mem_image.mp (f (idx i)).property
  have hEnd (i : ℕ) : IsEnd (PieceTrue σ P θ) (t i) := by
    obtain ⟨q, hq, he⟩ := ht i
    rw [←he, ←hf q hq]
    exact O.is_end q
  have hbefore (i : ℕ) : t i < L := by
    obtain ⟨q, hq, he⟩ := ht i
    exact he ▸ hb q hq
  -- The piece immediately after each earlier block contains a false point.
  have sep (i : ℕ) : ∃ z : σ.Time, i ≤ n →
      ¬ σ.Satisfies θ z ∧ (P.interval (t i)).right ≤ z.val ∧
      (∀ j : Fin P.size, t i < j → PieceTrue σ P θ j →
        ∀ y ∈ (P.interval j).carrier, z.val < y) := by
    by_cases hi : i ≤ n
    · let j : Fin P.size := ⟨(t i).val + 1, by have := (hbefore i).trans_le hle; omega⟩
      have hn := (hEnd i).2 j rfl
      unfold PieceTrue at hn
      push Not at hn
      obtain ⟨z, hz, hn⟩ := hn
      have hij : t i < j := Nat.lt_succ_self _
      refine ⟨z, fun _ => ⟨hn, (P.ordered hij).trans (MarkedInterval.left_le_of_mem hz), ?_⟩⟩
      intro l hil htl y hy
      have hjl : j < l := by
        have hne : j ≠ l := fun h => hn ((h.symm ▸ htl : PieceTrue σ P θ j) z hz)
        have hval : j.val = (t i).val + 1 := rfl
        omega
      exact point_lt_of_index_lt P hjl hz hy
    · obtain ⟨x, _⟩ := piece_point σ P K
      exact ⟨x, fun h => False.elim (hi h)⟩
  choose z hz using sep
  let v (i : ℕ) := separatorTime kind I (P.interval (t i)).right (z i).val
  have hkey (i : ℕ) (hi : i ≤ n) :
      (J.left ≤ v i ∧ (J.left = v i → J.leftBoundary.Includes)) ∧
      (∀ y : σ.Time, (z i).val < y.val → σ.Satisfies θ y → v i < y.val + I.lower) := by
    obtain ⟨q, hq, he⟩ := ht i
    have hb : t i < K := (hbefore i).trans_le hle
    have h := separatorTime_bounds O hk q (hm hq) (by rw [he]; exact hb) (z i)
      (by rw [he]; exact (hz i hi).2.1) (hz i hi).1
    rw [he] at h
    exact h
  have hg : ∀ i < n, I.upper - I.lower ≤ v (i + 1) - v i := by
    intro i hi
    obtain ⟨y, hy⟩ := piece_point σ P (t (i + 1))
    have hyt := (hEnd (i + 1)).1 y hy
    have hx := (hz i hi.le).2.2 _ (mono i (i + 1) (by omega) (by omega)) (hEnd _).1 y.val hy
    have hzy : y.val < (z (i + 1)).val := by
      have hle := (MarkedInterval.le_right_of_mem hy).trans (hz (i + 1) hi).2.1
      exact hle.lt_of_ne (fun h => (hz (i + 1) hi).1 ((Subtype.ext h : y = z (i + 1)) ▸ hyt))
    exact le_of_lt <| separatorTime_gap (φ := φ) I kind _ _ _ _ _ hx hzy (MarkedInterval.le_right_of_mem hy)
      hyt (hz i hi.le).1 (hz (i + 1) hi).1 ((hkey i hi.le).2 y hx hyt)
  have heq : A.card + 1 = n + 2 := by omega
  change A.card + 1 ≤ _
  rw [heq]
  apply count_of_separator_gaps _ _ _ I.nonSingular n v hg J.leftBoundary.Includes
    (hkey 0 (by omega)).1
  have hh : ∀ y ∈ (P.interval L).carrier, v n < y + I.lower := by
    intro y hy
    let x : σ.Time := ⟨y, piece_subset_domain σ P L hy⟩
    exact (hkey n le_rfl).2 x ((hz n le_rfl).2.2 L (hbefore n) htL y hy) (htL x hy)
  rcases hle.eq_or_lt with he | he
  · rw [he] at hh
    exact upper_bound_at_left J (P.nonempty K) _ _ hh
  · obtain ⟨y, hy⟩ := P.nonempty L
    have h := (MarkedInterval.le_right_of_mem hy).trans (P.ordered he)
    have hu : v n < J.left + I.lower := (hh y hy).trans_le (by dsimp [J]; linarith)
    exact ⟨hu.le, fun _ => hu⟩

/-- Count all but the last tracked truth block via a false separator after each.
For F take separator + lower. For G take block endpoint + upper.
These numbers lie in a window of width lower, with at least one strict end. -/
theorem boundedFamily_card_bound (O : InputOrigins σ P α k N)
    (kind : TemporalKind) (I : BoundedTimeInterval) (φ : Formula Var) :
    (boundedFamily N kind (.bounded I) φ).card ≤ ⌈I.upper / (I.upper - I.lower)⌉₊ := by
  classical
  by_cases hk : k.val < P.size
  case neg =>
    have hz : boundedFamily N kind (.bounded I) φ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q _
      exact O.no_bounded_at_terminal (by omega) q.val q.property.1
    simp [hz]
  let K : Fin P.size := ⟨k.val, hk⟩
  let A := boundedFamily N kind (.bounded I) φ
  let θ := boundedTemporal kind I φ
  have hf : ∀ q ∈ A, q.val.formula = θ := by
    intro q hq
    exact (family_formula hq).trans (by cases kind <;> rfl)
  by_cases hn : A.Nonempty
  case neg =>
    change A.card ≤ _
    simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨q,hq,hmax⟩ := Finset.exists_max_image A O.last hn
  let L := min (O.last q) K
  have hl : Connected (PieceTrue σ P θ) L (O.last q) := by
    rw [← hf q hq]
    rcases O.classification q with ⟨_, hc⟩ | he
    · have hle : K ≤ O.last q := connected_le_end (O.block q) K hc
      rw [show L = K from min_eq_right hle]
      exact hc
    · rw [show L = O.last q from min_eq_left (le_of_lt he)]
      exact connected_refl _ (O.is_end q).1
  have before : ∀ p ∈ A.erase q, O.last p < L := by
    intro p hp
    obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hp
    have hle := hmax p hp
    by_contra hn
    have hc : Connected (PieceTrue σ P θ) (O.last p) (O.last q) := by
      intro j hj hj'
      have hv : L.val ≤ (O.last p).val := le_of_not_gt hn
      exact hl j (by omega) (by omega)
    have hend : ∀ p ∈ A, IsEnd (PieceTrue σ P θ) (O.last p) := by
      intro r hr
      rw [← hf r hr]
      exact O.is_end r
    have he := end_unique ⟨O.last p, hend p hp⟩ ⟨O.last q, hend q hq⟩ hc
    exact hne (O.injective_per_formula p q ((hf p hp).trans (hf q hq).symm)
      (congrArg Subtype.val he))
  have h := count_before_true O kind I φ hk L (min_le_right _ _) (connected_left hl)
    (A.erase q) (Finset.erase_subset _ _) before
  rw [Finset.card_erase_add_one hq] at h
  exact h

theorem endedFamily_card_bound (O : InputOrigins σ P α k N)
    (kind : TemporalKind) (I : BoundedTimeInterval) (φ : Formula Var) (_hk : k.val < P.size) :
    (O.endedFamily kind (.bounded I) φ).card ≤ ⌈I.upper / (I.upper - I.lower)⌉₊ := by
  classical
  unfold endedFamily
  exact (Finset.card_filter_le _ _).trans (O.boundedFamily_card_bound kind I φ)

end InputOrigins

namespace TruthPartitionIntervals

omit [DecidableEq Clock] in
private theorem unbounded_always_piece_forward
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (a : NNReal) (φ : Formula Var)
    (i j : Fin P.size) (hij : i≤j)
    (hi : PieceTrue σ P (Formula.always (.unbounded a) φ) i) :
    PieceTrue σ P (Formula.always (.unbounded a) φ) j := by
  rcases lt_or_eq_of_le hij with hlt | rfl
  · obtain ⟨x,hx⟩ := piece_point σ P i
    intro z hz
    exact Finiteness.Alternation.signal_unbounded_always_forward σ a φ x z
      (point_lt_of_index_lt P hlt hx hz).le (hi x hx)
  · exact hi

omit [DecidableEq Clock] in
private theorem unbounded_eventually_piece_backward
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (a : NNReal) (φ : Formula Var)
    (i j : Fin P.size) (hij : i≤j)
    (hj : PieceTrue σ P (Formula.eventually (.unbounded a) φ) j) :
    PieceTrue σ P (Formula.eventually (.unbounded a) φ) i := by
  rcases lt_or_eq_of_le hij with hlt | rfl
  · obtain ⟨y,hy⟩ := piece_point σ P j
    intro z hz
    exact Finiteness.Alternation.signal_unbounded_eventually_backward σ a φ z y
      (point_lt_of_index_lt P hlt hz hy).le (hj y hy)
  · exact hj

omit [DecidableEq Clock] in
/-- Actual unbounded unary temporal truth has at most one consecutive block.
The proof uses semantic monotonicity, not a finite-window alternation bound. -/
theorem unbounded_truthBlock_unique
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (kind : TemporalKind)
    (a : NNReal) (φ : Formula Var)
    (b c : TruthBlock σ P (timedFormula kind (.unbounded a) φ)) : b=c := by
  apply end_unique b c
  intro j hl hr
  rcases le_total b.val c.val with hbc | hcb
  · have hbc' : b.val.val≤c.val.val := hbc
    have hL : b.val≤j := by change b.val.val≤j.val; simpa only [min_eq_left hbc'] using hl
    have hR : j≤c.val := by change j.val≤c.val.val; simpa only [max_eq_right hbc'] using hr
    cases kind with
    | always => exact unbounded_always_piece_forward σ P a φ b.val j hL b.property.1
    | eventually => exact unbounded_eventually_piece_backward σ P a φ j c.val hR c.property.1
  · have hcb' : c.val.val≤b.val.val := hcb
    have hL : c.val≤j := by change c.val.val≤j.val; simpa only [min_eq_right hcb'] using hl
    have hR : j≤b.val := by change j.val≤b.val.val; simpa only [max_eq_left hcb'] using hr
    cases kind with
    | always => exact unbounded_always_piece_forward σ P a φ c.val j hL c.property.1
    | eventually => exact unbounded_eventually_piece_backward σ P a φ j b.val hR b.property.1

end TruthPartitionIntervals

namespace InputOrigins
variable {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    {N : Section3.StateForm Clock Var}

/-- Connected and ended locals together share the single unbounded truth block. -/
theorem unboundedFamily_card_le_one (O : InputOrigins σ P α k N)
    (kind : TemporalKind) (a : NNReal) (φ : Formula Var) :
    (boundedFamily N kind (.unbounded a) φ).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro q hq r hr
  have hqf := family_formula hq
  have hrf := family_formula hr
  let b : TruthBlock σ P (timedFormula kind (.unbounded a) φ) :=
    ⟨O.last q,by rw [←hqf]; exact O.is_end q⟩
  let c : TruthBlock σ P (timedFormula kind (.unbounded a) φ) :=
    ⟨O.last r,by rw [←hrf]; exact O.is_end r⟩
  have he := unbounded_truthBlock_unique σ P kind a φ b c
  exact O.injective_per_formula q r (hqf.trans hrf.symm) (congrArg Subtype.val he)

theorem boundedFamily_card_le_resolution (O : InputOrigins σ P α k N)
    (kind : TemporalKind) (T : TimeInterval) (φ : Formula Var) :
    (boundedFamily N kind T φ).card ≤ intervalResolution T := by
  cases T with
  | bounded I => exact O.boundedFamily_card_bound kind I φ
  | unbounded a => exact O.unboundedFamily_card_le_one kind a φ

/-- If the family is true now, the ended two-clock origins leave room for
one upper source. Infinite upper bounds admit only one truth block. -/
theorem endedFamily_card_add_one_le_resolution (O : InputOrigins σ P α k N)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (hk : k.val < P.size)
    (hnow : PieceTrue σ P (timedFormula kind I φ) ⟨k.val,hk⟩) :
    (O.endedFamily kind I φ).card + 1 ≤ intervalResolution I := by
  classical
  cases I with
  | bounded I =>
    refine count_before_true O kind I φ hk ⟨k.val,hk⟩ le_rfl ?_ _
      (Finset.filter_subset _ _) ?_
    · cases kind <;> exact hnow
    · exact fun q hq => (O.classification q).resolve_left (Finset.mem_filter.mp hq).2
  | unbounded a =>
    have hzero : O.endedFamily kind (.unbounded a) φ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hq
      obtain ⟨c,d,m,r,hs⟩ := (mem_boundedFamily _ _ _ _ _).mp hmem
      have hf : q.val.formula = timedFormula kind (.unbounded a) φ := by
        rw [hs]
        cases kind <;> rfl
      apply hne
      refine ⟨hk, ?_⟩
      have hend := O.is_end q
      rw [hf] at hend ⊢
      obtain ⟨B,hB⟩ := exists_block _ _ hnow
      have he := unbounded_truthBlock_unique σ P kind a φ B ⟨O.last q,hend⟩
      rw [he] at hB
      exact hB
    rw [hzero]
    exact le_rfl

end InputOrigins
end STLTableau.Section4.Finiteness
