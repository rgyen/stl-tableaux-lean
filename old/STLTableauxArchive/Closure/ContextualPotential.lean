/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableaux.Closure.Catalogue.FaithfulContextualCatalogue
import STLTableauxArchive.Closure.Expansion.BranchwiseClosure
import STLTableaux.Closure.Expansion.BranchwiseUnion

/-! Open-predicate potential and literal expansion bounds for the contextual catalogue. -/
namespace STLTableau.Section3
variable {Clock Var : Type*}

namespace FaithfulClosure

theorem predicate_rename_injective (e : Equiv.Perm Clock) :
    Function.Injective (Predicate.rename e : Predicate Clock Var → Predicate Clock Var) := by
  have hinv : ∀ p : Predicate Clock Var, (p.rename e).rename e.symm = p := by
    intro p
    cases p <;> simp [Predicate.rename]
  intro p q hpq
  calc
    p = (p.rename e).rename e.symm := (hinv p).symm
    _ = (q.rename e).rename e.symm := congrArg (Predicate.rename e.symm) hpq
    _ = q := hinv q

theorem statePredicates_rename [DecidableEq (Predicate Clock Var)] (S : StateForm Clock Var) (e : Equiv.Perm Clock) :
    statePredicates (S.rename e) = (statePredicates S).image (Predicate.rename e) := by
  classical
  ext p
  simp only [mem_statePredicates, Finset.mem_image]
  constructor
  · rintro ⟨l, hl, he⟩
    cases l with
    | terminal => cases he
    | marker m => cases he
    | predicate q => exact ⟨q, hl, Local.predicate.inj he⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨.predicate q, hq, rfl⟩

theorem alpha_current_card {F G : TransitionForm Clock Var}
    (ha : TransitionForm.AlphaEquivalent F G) :
    (statePredicates F.current).card = (statePredicates G.current).card := by
  classical
  induction ha with
  | refl => rfl
  | outer F e hf =>
      change (statePredicates (F.current.rename e)).card = _
      rw [statePredicates_rename, Finset.card_image_of_injective (statePredicates F.current)
        (predicate_rename_injective (Var := Var) e)]
  | next => rfl
  | symm h ih => exact ih.symm
  | trans h g ih ig => exact ih.trans ig

end FaithfulClosure

namespace ConcreteContextual

theorem ruleClosed_mono [DecidableEq Clock]
    {Φ Ψ : TransitionForm Clock Var} (hs : SyntacticallySubsumed Φ Ψ)
    (p : Predicate Clock Var) (hc : catalogue.RuleClosedFor Φ p) :
    catalogue.RuleClosedFor Ψ p := by
  rcases hc with hn | ⟨B, hb, hB⟩
  · left
    rintro ⟨C, hC⟩
    exact hn (branch_change_reset hC Φ.current.resets)
  · right
    exact branch_rebase hb (hB.trans hs)

theorem branch_card [DecidableEq Clock]
    {p : Predicate Clock Var} {Λ : ClockResetSet Clock} {B : TransitionForm Clock Var}
    (hb : catalogue.Branch p Λ B) : (FaithfulClosure.statePredicates B.current).card ≤ 2 := by
  obtain ⟨R, A, hR, ha, rfl⟩ := hb
  change (FaithfulClosure.statePredicates A.current).card ≤ 2
  rw [FaithfulClosure.alpha_current_card ha]
  exact FaithfulClosure.mixed_branch_card hR

/-- A compatible branch closes `p` and can add only the
strictly smaller current predicates present in that branch. -/
theorem union_rank_decrease [DecidableEq Clock]
    (Φ B : TransitionForm Clock Var) (p : Predicate Clock Var)
    (hp : Local.predicate p ∈ Φ.current.locals)
    (hopen : ¬ catalogue.RuleClosedFor Φ p)
    (hb : catalogue.Branch p Φ.current.resets B)
    (hcompat : Φ.UnionCompatible B) :
    FaithfulClosure.rank catalogue (Φ.union B) < FaithfulClosure.rank catalogue Φ := by
  classical
  have hpclosed : catalogue.RuleClosedFor (Φ.union B) p :=
    Or.inr (branch_rebase hb hcompat.right)
  apply FaithfulClosure.rank_decrease catalogue Φ (Φ.union B) p
    (FaithfulClosure.statePredicates B.current) hp hopen
  · intro q hq
    obtain ⟨hql, hqo⟩ := (FaithfulClosure.mem_openPredicates catalogue _ q).1 hq
    rw [Finset.mem_union]
    rcases hql with hqΦ | hqB
    · left
      apply Finset.mem_erase.mpr
      refine ⟨?_, (FaithfulClosure.mem_openPredicates catalogue Φ q).2 ⟨hqΦ, ?_⟩⟩
      · intro heq
        subst q
        exact hqo hpclosed
      · intro hclosed
        exact hqo (ruleClosed_mono hcompat.left q hclosed)
    · right
      exact (FaithfulClosure.mem_statePredicates B.current q).2 hqB
  · exact branch_card hb
  · intro q hq
    exact catalogue.branch_reduced hb q
      ((FaithfulClosure.mem_statePredicates B.current q).1 hq)

variable [DecidableEq Clock]

/-- A literal expansion at an open predicate strictly decreases the sum of
`3 ^ complexity` over the open current predicates. -/
theorem branchwise_open_potential_decrease
    {F G : TransitionForm Clock Var} {p : Predicate Clock Var}
    (hp : p ∈ branchwiseCurrent F) (ho : ¬ catalogue.RuleClosedFor F p)
    (hs : catalogue.BranchwisePExpansion p F G) :
    FaithfulClosure.rank catalogue G < FaithfulClosure.rank catalogue F := by
  rcases hs.eq_union_or_identity with ⟨hc, _⟩ | ⟨B, hb, hu, rfl⟩
  · exact (ho hc).elim
  · exact union_rank_decrease F B p hp ho hb hu

/-- Every open literal search prefix is bounded by the initial potential,
uniformly in the target closure and in every choice of fresh names. -/
theorem ClosureGuidedPrefix.length_le_potential
    {F U : TransitionForm Clock Var} {n : ℕ}
    {A : ℕ → TransitionForm Clock Var} (h : ClosureGuidedPrefix F U n A) :
    n ≤ FaithfulClosure.rank catalogue F := by
  have aux : ∀ i ≤ n,
      FaithfulClosure.rank catalogue (A i) + i ≤ FaithfulClosure.rank catalogue F := by
    intro i
    induction i with
    | zero => intro _; simp only [h.start, Nat.add_zero, le_refl]
    | succ i ih =>
      intro hi
      obtain ⟨p, hp, ho, hs⟩ := h.step i (by omega)
      have hd := branchwise_open_potential_decrease hp ho hs
      have hb := ih (by omega)
      omega
  have := aux n le_rfl
  omega

/-- Every minimal closure is reached at a literal expansion level bounded
by the same finite potential of the source. No finiteness of the clock type
or of an expansion level is assumed. -/
theorem minimal_closure_mem_branchwise_level_le_potential
    {F U : TransitionForm Clock Var} (hc : catalogue.IsClosure F U) :
    ∃ i ≤ FaithfulClosure.rank catalogue F, U ∈ branchwiseExpansionLevel F i :=
  guided_closure_of_length_bound (FaithfulClosure.rank catalogue F) hc
    (fun _ _ h => h.length_le_potential)

/-- A closed form can stutter at any current predicate in the literal family. -/
theorem closed_mem_later_literal_level
    {F U : TransitionForm Clock Var} {i : ℕ}
    (h : U ∈ branchwiseExpansionLevel F i) (hc : catalogue.IsClosed U)
    {p : Predicate Clock Var} (hp : p ∈ branchwiseCurrent U) :
    ∀ j, U ∈ branchwiseExpansionLevel F (i + j) := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih => exact ⟨U, ih, p, hp, Or.inl ⟨hc p hp, rfl⟩⟩

/-- Strengthened C.15: the source's open-predicate potential is an explicit
common *literal* expansion level for all its minimal closures. -/
theorem all_closures_mem_branchwise_level_at_potential
    (F : TransitionForm Clock Var) :
    ∀ U, catalogue.IsClosure F U →
      U ∈ branchwiseExpansionLevel F (FaithfulClosure.rank catalogue F) := by
  classical
  intro U hc
  obtain ⟨i, hi, hm⟩ := minimal_closure_mem_branchwise_level_le_potential hc
  by_cases hp : (branchwiseCurrent F).Nonempty
  · obtain ⟨p, hp⟩ := hp
    have hpU : p ∈ branchwiseCurrent U := hc.extension.current.locals hp
    have he : i + (FaithfulClosure.rank catalogue F - i) =
        FaithfulClosure.rank catalogue F := Nat.add_sub_of_le hi
    rw [← he]
    exact closed_mem_later_literal_level hm hc.closed hpU _
  · have hz : FaithfulClosure.rank catalogue F = 0 := by
      have he : FaithfulClosure.openPredicates catalogue F = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hpOpen
        exact hp ⟨p, ((FaithfulClosure.mem_openPredicates catalogue F p).1 hpOpen).1⟩
      simp [FaithfulClosure.rank, FaithfulClosure.potential, he]
    have hi0 : i = 0 := by omega
    simpa only [hz, hi0] using hm

end ConcreteContextual
end STLTableau.Section3
