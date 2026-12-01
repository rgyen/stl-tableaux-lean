import STLTableaux.Closure.Expansion.BranchwiseUnion
import STLTableaux.Closure.Expansion.BranchwiseClosure

/-! A uniform bound for literal, open-predicate closure search. The potential
counts only predicates that are not yet rule-closed. This proof does not
alpha-convert the working transition, quotient prefixes, or replay branches.
The raw `ConcreteMixed` results and the alpha-enabled `ConcreteContextual`
results are separate; this module does not identify the two catalogues. -/
namespace STLTableau.Section3

variable {Clock Var : Type*} [DecidableEq Clock]

namespace ClosureCatalogue

omit [DecidableEq Clock] in
/-- A syntactic potential criterion for a catalogue, independently of how its
branches are represented. The extra facts are closure monotonicity, closure
of the selected predicate, and at most two current children per rule branch. -/
theorem BranchwisePExpansion.open_potential_decrease
    (E : ClosureCatalogue Clock Var)
    (hmono : ∀ {F G : TransitionForm Clock Var}, SyntacticallySubsumed F G →
      ∀ p, E.RuleClosedFor F p → E.RuleClosedFor G p)
    (hwidth : ∀ {p Λ B}, E.Branch p Λ B →
      (FaithfulClosure.statePredicates B.current).card ≤ 2)
    (hclose : ∀ {p F G}, E.BranchwisePExpansion p F G → E.RuleClosedFor G p)
    {F G : TransitionForm Clock Var} {p : Predicate Clock Var}
    (hp : Local.predicate p ∈ F.current.locals) (ho : ¬ E.RuleClosedFor F p)
    (hs : E.BranchwisePExpansion p F G) :
    FaithfulClosure.rank E G < FaithfulClosure.rank E F := by
  classical
  rcases hs.eq_union_or_identity with ⟨hc, _⟩ | ⟨B, hb, hu, rfl⟩
  · exact (ho hc).elim
  · have hpclosed : E.RuleClosedFor (F.union B) p := hclose hs
    apply FaithfulClosure.rank_decrease E F (F.union B) p
      (FaithfulClosure.statePredicates B.current) hp ho
    · intro q hq
      obtain ⟨hql, hqo⟩ := (FaithfulClosure.mem_openPredicates E _ q).1 hq
      rw [Finset.mem_union]
      rcases hql with hqF | hqB
      · left
        apply Finset.mem_erase.mpr
        refine ⟨?_, (FaithfulClosure.mem_openPredicates E F q).2 ⟨hqF, ?_⟩⟩
        · intro heq; subst q; exact hqo hpclosed
        · intro hc; exact hqo (hmono hu.left q hc)
      · right
        exact (FaithfulClosure.mem_statePredicates B.current q).2 hqB
    · exact hwidth hb
    · intro q hq
      exact E.branch_reduced hb q ((FaithfulClosure.mem_statePredicates B.current q).1 hq)

end ClosureCatalogue

namespace ConcreteMixed

/-- Literal rule-schema expansion closes its selected predicate without
changing any clock name in the source or in the chosen rule instance. -/
theorem branchwise_target_ruleClosed
    {F G : TransitionForm Clock Var} {p : Predicate Clock Var}
    (hs : catalogue.BranchwisePExpansion p F G) : catalogue.RuleClosedFor G p := by
  rcases hs with ⟨hc, rfl⟩ | ⟨B, hb, _, hBG, _⟩
  · exact hc
  · exact Or.inr (FaithfulClosure.mixed_branch_rebase hb hBG)

/-- The potential decreases for the original mixed rule-schema catalogue,
without branch alpha conversion or source-next renaming. Compatibility is
certified by the actual syntactic expansion witness, not assumed to exist
for every transition form. -/
theorem branchwise_open_potential_decrease
    {F G : TransitionForm Clock Var} {p : Predicate Clock Var}
    (hp : Local.predicate p ∈ F.current.locals) (ho : ¬ catalogue.RuleClosedFor F p)
    (hs : catalogue.BranchwisePExpansion p F G) :
    FaithfulClosure.rank catalogue G < FaithfulClosure.rank catalogue F :=
  ClosureCatalogue.BranchwisePExpansion.open_potential_decrease catalogue
    (fun h p hc => FaithfulClosure.mixed_ruleClosed_mono h p hc)
    (fun hb => FaithfulClosure.mixed_branch_card hb)
    (fun h => branchwise_target_ruleClosed h) hp ho hs

/-- Uniform finite search bound for literal raw rule instances: every step
must expand a current predicate that is not yet rule-closed. This does not
assert the existence of a compatible satisfied step from an arbitrary input. -/
theorem open_expansion_length_le_potential
    (A : ℕ → TransitionForm Clock Var) (n : ℕ)
    (hs : ∀ i < n, ∃ p, Local.predicate p ∈ (A i).current.locals ∧
      ¬ catalogue.RuleClosedFor (A i) p ∧
      catalogue.BranchwisePExpansion p (A i) (A (i + 1))) :
    n ≤ FaithfulClosure.rank catalogue (A 0) := by
  have aux : ∀ i ≤ n,
      FaithfulClosure.rank catalogue (A i) + i ≤ FaithfulClosure.rank catalogue (A 0) := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      obtain ⟨p, hp, ho, he⟩ := hs i (by omega)
      have hd := branchwise_open_potential_decrease hp ho he
      have hb := ih (by omega)
      omega
  have := aux n le_rfl
  omega

/-- No infinite literal sequence can keep expanding open current predicates.
This holds for every clock type, including the pre-finiteness infinite set. -/
theorem no_infinite_open_expansions
    (A : ℕ → TransitionForm Clock Var)
    (hs : ∀ i, ∃ p, Local.predicate p ∈ (A i).current.locals ∧
      ¬ catalogue.RuleClosedFor (A i) p ∧
      catalogue.BranchwisePExpansion p (A i) (A (i + 1))) : False := by
  have hb := open_expansion_length_le_potential A
    (FaithfulClosure.rank catalogue (A 0) + 1) (fun i _ => hs i)
  omega

omit [DecidableEq Clock] in
private theorem underReset_empty (F : TransitionForm Clock Var) :
    F.underReset ClockResetSet.empty = F := by
  have hR (R : ClockResetSet Clock) : R.union ClockResetSet.empty = R := by
    have ext {A B : ClockResetSet Clock} (h : A.value = B.value) : A = B := by
      cases A; cases B; cases h; rfl
    apply ext
    funext c
    change (match R.value c with | some a => some a | none => none) = R.value c
    cases R.value c <;> rfl
  cases F with
  | mk S N => cases S; simp only [TransitionForm.underReset, hR]

/-- Factor the ambient reset out of an actual raw rule instance. -/
private theorem branch_factor {p : Predicate Clock Var} {Λ : ClockResetSet Clock}
    {B : TransitionForm Clock Var} (hb : catalogue.Branch p Λ B) :
    ∃ R, catalogue.Branch p ClockResetSet.empty R ∧ B = R.underReset Λ := by
  rcases hb with h | h | h
  · obtain ⟨p₀, R, J, F, rfl, hr, hm, hn, rfl⟩ := h
    exact ⟨F, Or.inl ⟨p₀, R, J, F, rfl, hr, hm, hn, (underReset_empty F).symm⟩, rfl⟩
  · obtain ⟨p₀, R, J, F, rfl, hr, hm, hn, rfl⟩ := h
    exact ⟨F, Or.inr (Or.inl
      ⟨p₀, R, J, F, rfl, hr, hm, hn, (underReset_empty F).symm⟩), rfl⟩
  · obtain ⟨c, m, kind, a, φ, F, rfl, hn, rfl⟩ := h
    exact ⟨F, Or.inr (Or.inr
      ⟨c, m, kind, a, φ, F, rfl, hn, (underReset_empty F).symm⟩), rfl⟩

/-- A branch witnessed inside a fixed target can be used with the source's
ambient reset, keeping the target's literal clock names throughout. -/
theorem branch_under_source_subsumed
    {p : Predicate Clock Var} {F U B : TransitionForm Clock Var}
    (hp : Local.predicate p ∈ F.current.locals) (hFU : SyntacticallySubsumed F U)
    (hb : catalogue.Branch p U.current.resets B) (hBU : SyntacticallySubsumed B U) :
    ∃ A, catalogue.Branch p F.current.resets A ∧ SyntacticallySubsumed A U := by
  obtain ⟨R, hR, rfl⟩ := branch_factor hb
  have hbranch : catalogue.Branch p F.current.resets (R.underReset F.current.resets) := by
    rcases hR with h | h | h
    · obtain ⟨p₀, E, J, H, rfl, hr, hm, hn, he⟩ := h
      rw [underReset_empty H] at he
      subst R
      exact Or.inl ⟨p₀, E, J, H, rfl, hr, hm, hn, rfl⟩
    · obtain ⟨p₀, E, J, H, rfl, hr, hm, hn, he⟩ := h
      rw [underReset_empty H] at he
      subst R
      exact Or.inr (Or.inl ⟨p₀, E, J, H, rfl, hr, hm, hn, rfl⟩)
    · obtain ⟨c, m, kind, a, φ, H, rfl, hn, he⟩ := h
      rw [underReset_empty H] at he
      subst R
      exact Or.inr (Or.inr ⟨c, m, kind, a, φ, H, rfl, hn, rfl⟩)
  refine ⟨R.underReset F.current.resets, hbranch, ?_⟩
  refine ⟨⟨hBU.current.guards, ?_, hBU.current.locals⟩, ?_, hBU.next⟩
  · intro c a hc
    change (R.current.resets.union F.current.resets).value c = some a at hc
    cases he : R.current.resets.value c with
    | none => exact hFU.current.resets c a (by simpa only [ClockResetSet.union, he] using hc)
    | some b =>
      apply hBU.current.resets c a
      change (R.current.resets.union U.current.resets).value c = some a
      simpa only [ClockResetSet.union, he] using hc
  · apply Set.disjoint_left.2
    intro c hcU hc
    change c ∈ R.bodyFreeClocks \ (R.current.resets.union F.current.resets).clocks at hc
    have hn := hc.2
    rw [ClockResetSet.clocks_union] at hn
    have hcR : c ∈ R.freeClocks := Or.inr ⟨hc.1, fun h => hn (Or.inl h)⟩
    have hcP := branch_freeClocks hR hcR
    exact Set.disjoint_left.1 hFU.outerFresh hcU
      ⟨Or.inl ⟨.predicate p, hp, hcP⟩, fun h => hn (Or.inr h)⟩

abbrev literalExpansionLevel :=
  BranchwiseExpansion.level (catalogue (Clock := Clock) (Var := Var)).BranchwisePExpansion
    (fun F => {p | Local.predicate p ∈ F.current.locals})

private theorem literal_level_cons {F G U : TransitionForm Clock Var}
    {p : Predicate Clock Var} (hp : Local.predicate p ∈ F.current.locals)
    (hs : catalogue.BranchwisePExpansion p F G) (n : ℕ)
    (hm : U ∈ literalExpansionLevel G n) : U ∈ literalExpansionLevel F (n + 1) := by
  induction n generalizing U with
  | zero =>
    have he : U = G := hm
    subst U
    exact ⟨F, rfl, p, hp, hs⟩
  | succ n ih =>
    obtain ⟨H, hH, q, hq, he⟩ := hm
    exact ⟨H, ih hH, q, hq, he⟩

/-- Raw-schema C.15 reachability with a uniform source bound. This proves
reachability of a *given* minimal closure, not closure existence. -/
theorem minimal_closure_mem_literal_level_le_potential
    {F U : TransitionForm Clock Var} (hc : catalogue.IsClosure F U) :
    ∃ i ≤ FaithfulClosure.rank catalogue F, U ∈ literalExpansionLevel F i := by
  classical
  have reach : ∀ n A, FaithfulClosure.rank catalogue A = n →
      SyntacticallySubsumed F A → SyntacticallySubsumed A U →
      ∃ i ≤ n, U ∈ literalExpansionLevel A i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hn hFA hAU
      by_cases he : A = U
      · subst A; exact ⟨0, Nat.zero_le n, rfl⟩
      have hopen : ¬ catalogue.IsClosed A := fun hA =>
        he (hAU.antisymm (hc.minimal A hFA hA hAU))
      unfold ClosureCatalogue.IsClosed at hopen
      push Not at hopen
      obtain ⟨p, hp, ho⟩ := hopen
      rcases hc.closed p (hAU.current.locals hp) with hnone | ⟨B, hb, hBU⟩
      · exact (ho (Or.inl (fun ⟨C, hC⟩ =>
          hnone (FaithfulClosure.mixed_branch_change_reset hC U.current.resets)))).elim
      · obtain ⟨B', hb', hB'U⟩ := branch_under_source_subsumed hp hAU hb hBU
        obtain ⟨G, hs, hGU⟩ := catalogue.branchwisePExpansion_exists_below hb' hAU hB'U
        have hd := branchwise_open_potential_decrease hp ho hs
        obtain ⟨i, hi, hm⟩ := ih (FaithfulClosure.rank catalogue G)
          (by omega) G rfl (hFA.trans hs.extension) hGU
        exact ⟨i + 1, by omega, literal_level_cons hp hs i hm⟩
  exact reach _ F rfl (.refl F) hc.extension

/-- Raw-schema C.15: all minimal closures occur at the common literal level
specified by the source's open-predicate potential. -/
theorem all_closures_mem_literal_level_at_potential (F : TransitionForm Clock Var) :
    ∀ U, catalogue.IsClosure F U →
      U ∈ literalExpansionLevel F (FaithfulClosure.rank catalogue F) := by
  classical
  intro U hc
  obtain ⟨i, hi, hm⟩ := minimal_closure_mem_literal_level_le_potential hc
  by_cases hp : ∃ p, Local.predicate p ∈ F.current.locals
  · obtain ⟨p, hp⟩ := hp
    have pad : ∀ j, U ∈ literalExpansionLevel F (i + j) := by
      intro j
      induction j with
      | zero => exact hm
      | succ j ih =>
        have hpU := hc.extension.current.locals hp
        exact ⟨U, ih, p, hpU, Or.inl ⟨hc.closed p hpU, rfl⟩⟩
    have := pad (FaithfulClosure.rank catalogue F - i)
    simpa only [Nat.add_sub_of_le hi] using this
  · have hz : FaithfulClosure.rank catalogue F = 0 := by
      have he : FaithfulClosure.openPredicates catalogue F = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hpOpen
        exact hp ⟨p, ((FaithfulClosure.mem_openPredicates catalogue F p).1 hpOpen).1⟩
      simp [FaithfulClosure.rank, FaithfulClosure.potential, he]
    have hi0 : i = 0 := by omega
    simpa only [hz, hi0] using hm

end ConcreteMixed

namespace ConcreteContextual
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

run_elab do
  for name in #[``ConcreteMixed.branchwise_open_potential_decrease,
      ``ConcreteMixed.open_expansion_length_le_potential,
      ``ConcreteMixed.no_infinite_open_expansions,
      ``ConcreteMixed.all_closures_mem_literal_level_at_potential,
      ``branchwise_open_potential_decrease,
      ``ClosureGuidedPrefix.length_le_potential,
      ``minimal_closure_mem_branchwise_level_le_potential,
      ``all_closures_mem_branchwise_level_at_potential] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "literal potential bound: unexpected axiom {ax}"

end ConcreteContextual
end STLTableau.Section3
