/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Rules.Finite.Rules

/-! Direct completeness proofs for the disjunction, until, and release branches. -/

namespace STLTableau
open scoped STL
open STLTableau.ExpansionRule
variable {Clock Var : Type*}

/-- Full stability lets pointwise disjunction choose one branch for the
entire interval. In fact, stability of the first disjunct already suffices. -/
theorem plainOr_complete_at (φ ψ : Formula Var) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P) (hstable : σ.StablePartition (Formula.or φ ψ) P)
    (h : (σ, P, α, k)⊨ₚ((plainOr (Clock := Clock) φ ψ).source : Judgement Clock Var)) :
    branchSatisfied (plainOr φ ψ) σ P α k := by
  classical
  by_cases hk : k.1 < P.size
  · have hs : σ.Stable (P.interval ⟨k.1, hk⟩) φ :=
      hstable ⟨k.1, hk⟩ φ (.neg (.and_left (.neg (.refl φ))))
    simp only [plainOr, satisfies, dif_pos hk, predicateSatisfies] at h
    have hb : ((∀ t : σ.Time, t.1 ∈ P.interval ⟨k.1, hk⟩ → (σ, t)⊨φ) ∨
        (∀ t : σ.Time, t.1 ∈ P.interval ⟨k.1, hk⟩ → (σ, t)⊨ψ)) := by
      by_cases hφ : ∀ t : σ.Time, t.1 ∈ P.interval ⟨k.1, hk⟩ → (σ, t)⊨φ
      · exact Or.inl hφ
      · push Not at hφ
        obtain ⟨u, hu, hnu⟩ := hφ
        right
        intro t ht
        rcases (FiniteSignal.satisfies_or σ φ ψ t).1 (h t ht) with htφ | htψ
        · exact (hnu ((hs t u ht hu).1 htφ)).elim
        · exact htψ
    simpa [branchSatisfied, plainOr, satisfies, hk,
      predicateSatisfies] using hb
  · simp [satisfies, hk] at h

/-- Soundness and completeness of disjunction under the stability
assumption, including the terminal position. -/
theorem plainOr_correct_at (φ ψ : Formula Var) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P) (hstable : σ.StablePartition (Formula.or φ ψ) P) :
    ((σ, P, α, k)⊨ₚ((plainOr (Clock := Clock) φ ψ).source : Judgement Clock Var)) ↔
      branchSatisfied (plainOr φ ψ) σ P α k :=
  ⟨plainOr_complete_at φ ψ σ P α k hstable, plainOr_sound_at φ ψ σ P α k⟩

/-- Until completeness on a fully stable partition. A witness outside the
current piece provides one next-interval until point, then stability lifts it
to that entire piece. -/
theorem plainUntil_complete_at (φ ψ : Formula Var) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P)
    (hs : σ.StablePartition (Formula.untimedUntil φ ψ) P)
    (h : (σ, P, α, k)⊨ₚ((plainUntil (Clock := Clock) φ ψ).source : Judgement Clock Var)) :
    branchSatisfied (plainUntil φ ψ) σ P α k := by
  classical
  by_cases hk : k.1 < P.size
  · let i : Fin P.size := ⟨k.1, hk⟩
    have hU : ∀ t : σ.Time, t.1 ∈ P.interval i →
        (σ, t)⊨(Formula.untimedUntil φ ψ) := by
      simpa only [plainUntil, satisfies, dif_pos hk,
        predicateSatisfies] using h
    have hφ : ∀ t : σ.Time, t.1 ∈ P.interval i → (σ, t)⊨φ :=
      fun t ht => FiniteSignal.satisfies_left_of_until σ (.unbounded 0) φ ψ t (hU t ht)
    by_cases hψ : ∀ t : σ.Time, t.1 ∈ P.interval i → (σ, t)⊨ψ
    · refine ⟨Judgement.predicate (.plain φ) ∧ⱼ Judgement.predicate (.plain ψ),
        by simp [plainUntil], ?_⟩
      simp only [satisfies, dif_pos hk, predicateSatisfies]
      exact ⟨hφ, hψ⟩
    · have hnone : ∀ t : σ.Time, t.1 ∈ P.interval i → ¬((σ, t)⊨ψ) := by
        intro t ht htψ
        apply hψ
        intro v hv
        exact (hs i ψ (.until_right (.refl ψ)) t v ht hv).1 htψ
      obtain ⟨a, ha⟩ := P.nonempty i
      have haD : a ∈ σ.domain := by
        rw [← P.covers]
        exact Set.mem_iUnion.2 ⟨i, ha⟩
      let t : σ.Time := ⟨a, haD⟩
      obtain ⟨w, htw, hwψ, hprefix⟩ := hU t ha
      have htwle : t.1 ≤ w.1 := TimeInterval.le_of_mem_translate htw
      have hwNot : w.1 ∉ P.interval i := fun hw => hnone w hw hwψ
      have hn : k.1 + 1 < P.size := by
        by_contra hnot
        have hlast : i.1 + 1 = P.size := by dsimp [i]; omega
        exact hwNot (P.mem_last_of_le i hlast ha w.2 htwle)
      let j : Fin P.size := ⟨k.1 + 1, hn⟩
      have hadj : (P.interval i).right = (P.interval j).left :=
        P.adjacent_right_eq_left i hn
      obtain ⟨u, hu, huw⟩ := MarkedInterval.exists_mem_next_le_of_not_mem
        (P.interval i) (P.interval j) (P.nonempty i) (P.nonempty j) hadj
        (P.adjacent_rightBoundary_eq_complement_leftBoundary i hn) ha htwle hwNot
      have huD : u ∈ σ.domain := by
        rw [← P.covers]
        exact Set.mem_iUnion.2 ⟨j, hu⟩
      let v : σ.Time := ⟨u, huD⟩
      have htv : t.1 ≤ v.1 := (MarkedInterval.le_right_of_mem ha).trans
        (hadj ▸ MarkedInterval.left_le_of_mem hu)
      have hvU : (σ, v)⊨(Formula.untimedUntil φ ψ) := by
        refine ⟨w, ?_, hwψ, ?_⟩
        · change (0 : ℝ) ≤ w.1 - u
          exact sub_nonneg.mpr huw
        · intro z hvz hzw
          exact hprefix z (htv.trans hvz) hzw
      have hnext : ∀ z : σ.Time, z.1 ∈ P.interval j →
          (σ, z)⊨(Formula.untimedUntil φ ψ) := by
        intro z hz
        exact (hs j (Formula.untimedUntil φ ψ) (.refl _) v z hu hz).1 hvU
      refine ⟨Judgement.predicate (.plain φ) ∧ⱼ
        Xⱼ (Judgement.predicate (.plain (Formula.untimedUntil φ ψ))),
        by simp [plainUntil], ?_⟩
      simp only [satisfies, dif_pos hk, dif_pos hn, predicateSatisfies]
      exact ⟨hφ, hnext⟩
  · simp [satisfies, hk] at h

/-- Full correctness of the unclocked until rule under full stability. -/
theorem plainUntil_correct_at (φ ψ : Formula Var) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P)
    (hs : σ.StablePartition (Formula.untimedUntil φ ψ) P) :
    ((σ, P, α, k)⊨ₚ((plainUntil (Clock := Clock) φ ψ).source : Judgement Clock Var)) ↔
      branchSatisfied (plainUntil φ ψ) σ P α k :=
  ⟨plainUntil_complete_at φ ψ σ P α k hs, plainUntil_sound_at φ ψ σ P α k⟩

/-- Release completeness under full stability. If the left operand is
not uniformly true, it is uniformly false; the right operand must then hold.
A next-interval counterexample propagates backward by until soundness. -/
theorem plainRelease_complete_at (φ ψ : Formula Var) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P)
    (hs : σ.StablePartition (Formula.release (.unbounded 0) φ ψ) P)
    (h : (σ, P, α, k)⊨ₚ((plainRelease (Clock := Clock) φ ψ).source : Judgement Clock Var)) :
    branchSatisfied (plainRelease φ ψ) σ P α k := by
  classical
  by_cases hk : k.1 < P.size
  · let i : Fin P.size := ⟨k.1, hk⟩
    have hR : ∀ t : σ.Time, t.1 ∈ P.interval i →
        (σ, t)⊨(Formula.release (.unbounded 0) φ ψ) := by
      simpa only [plainRelease, satisfies, dif_pos hk,
        predicateSatisfies] using h
    by_cases hφ : ∀ t : σ.Time, t.1 ∈ P.interval i → (σ, t)⊨φ
    · refine ⟨Judgement.predicate (.plain φ), by simp [plainRelease], ?_⟩
      simp only [satisfies, dif_pos hk, predicateSatisfies]
      exact hφ
    · have hnφ : ∀ t : σ.Time, t.1 ∈ P.interval i → ¬((σ, t)⊨φ) := by
        intro t ht htφ
        apply hφ
        intro v hv
        exact (hs i φ (.neg (.until_left (.neg (.refl φ)))) t v ht hv).1 htφ
      have hψ : ∀ t : σ.Time, t.1 ∈ P.interval i → (σ, t)⊨ψ := by
        intro t ht
        by_contra hnot
        exact hR t ht (FiniteSignal.satisfies_untimedUntil_of_and
          σ (.neg φ) (.neg ψ) t (hnφ t ht) hnot)
      by_cases hn : k.1 + 1 < P.size
      · let j : Fin P.size := ⟨k.1 + 1, hn⟩
        have hnext : ∀ u : σ.Time, u.1 ∈ P.interval j →
            (σ, u)⊨(Formula.release (.unbounded 0) φ ψ) := by
          intro u hu hcounter
          have hcounterNext : ∀ v : σ.Time, v.1 ∈ P.interval j →
              (σ, v)⊨(Formula.untimedUntil (.neg φ) (.neg ψ)) := by
            intro v hv
            exact (hs j (Formula.untimedUntil (.neg φ) (.neg ψ))
              (.neg (.refl _)) u v hu hv).1 hcounter
          have hbranch : (σ, P, α, k)⊨ₚ
              (Judgement.predicate (.plain (.neg φ)) ∧ⱼ
                Xⱼ (Judgement.predicate (.plain
                  (Formula.untimedUntil (.neg φ) (.neg ψ))))) := by
            simp only [satisfies, dif_pos hk, dif_pos hn,
              predicateSatisfies]
            exact ⟨hnφ, hcounterNext⟩
          have hbad := plainUntil_next_sound (.neg φ) (.neg ψ) σ P α k hbranch
          simp only [satisfies, dif_pos hk, predicateSatisfies] at hbad
          obtain ⟨t, ht⟩ := P.nonempty i
          have htD : t ∈ σ.domain := by
            rw [← P.covers]
            exact Set.mem_iUnion.2 ⟨i, ht⟩
          exact hR ⟨t, htD⟩ ht (hbad ⟨t, htD⟩ ht)
        refine ⟨Judgement.predicate (.plain ψ) ∧ⱼ
          Xⱼ (Judgement.predicate (.plain (Formula.release (.unbounded 0) φ ψ))),
          by simp [plainRelease], ?_⟩
        simp only [satisfies, dif_pos hk, dif_pos hn, predicateSatisfies]
        exact ⟨hψ, hnext⟩
      · refine ⟨Judgement.predicate (.plain ψ) ∧ⱼ Xⱼ (∗ : Judgement Clock Var),
          by simp [plainRelease], ?_⟩
        simp only [satisfies, dif_pos hk, predicateSatisfies]
        exact ⟨hψ, by omega⟩
  · simp [satisfies, hk] at h

/-- Full correctness of the unclocked release rule under full stability. -/
theorem plainRelease_correct_at (φ ψ : Formula Var) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P)
    (hs : σ.StablePartition (Formula.release (.unbounded 0) φ ψ) P) :
    ((σ, P, α, k)⊨ₚ((plainRelease (Clock := Clock) φ ψ).source : Judgement Clock Var)) ↔
      branchSatisfied (plainRelease φ ψ) σ P α k :=
  ⟨plainRelease_complete_at φ ψ σ P α k hs, plainRelease_sound_at φ ψ σ P α k⟩

/-- Every until expansion branch needs the current unclocked predicate for the left operand;
this follows from the inclusive until semantics, without stability. -/
theorem plainUntil_implies_left (φ ψ : Formula Var) :
    (Judgement.predicate (.plain (Formula.untimedUntil φ ψ)) : Judgement Clock Var) ⇒ₚ
      Judgement.predicate (.plain φ) := by
  intro σ P α k h
  by_cases hk : k.1 < P.size
  · simp only [satisfies, dif_pos hk, predicateSatisfies] at h ⊢
    intro t ht
    exact FiniteSignal.satisfies_left_of_until σ (.unbounded 0) φ ψ t (h t ht)
  · simp only [satisfies, dif_neg hk] at h

end STLTableau
