import STLTableaux.Finiteness.Derivation.Pending.PendingComplexity

/-! Complexity barrier for new current unclocked temporal predicates. These facts
concern actual raw branch children; old context and boundary fusion are separate. -/
namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

/-- An unclocked temporal predicate has rank one above its companion predicate in the `↑` form. -/
theorem plain_timed_above_upper (c : Clock) (m : Marker) (kind : TemporalKind)
    (I : TimeInterval) (φ : Formula Var) :
    (Predicate.upper c m kind I φ).complexity <
      (Predicate.plain (timedFormula kind I φ) : Predicate Clock Var).complexity := by
  rw [plain_timed_complexity]
  simp only [Predicate.complexity]
  omega

/-- An unclocked temporal predicate likewise has rank one above its companion predicate in
the `↑↓` form. -/
theorem plain_timed_above_bounded (c d : Clock) (m ℓ : Marker) (kind : TemporalKind)
    (I : TimeInterval) (φ : Formula Var) :
    (Predicate.bounded c d m ℓ kind I φ).complexity <
      (Predicate.plain (timedFormula kind I φ) : Predicate Clock Var).complexity := by
  rw [plain_timed_complexity]
  simp only [Predicate.complexity]
  omega

/-- Maximality excludes an old unclocked temporal predicate once the selected source
has reached the rank of its companion predicate in the `↑` form. -/
theorem maximal_no_plain_timed
    (L : List (Local Clock Var)) (p : Predicate Clock Var)
    (hmax : ∀ q, Local.predicate q ∈ L → ¬q.IsAtomic → q.complexity ≤ p.complexity)
    (c : Clock) (m : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (hp : p.complexity ≤ (Predicate.upper c m kind I φ).complexity) :
    Local.predicate (Predicate.plain (timedFormula kind I φ)) ∉ L := by
  intro hq
  have hle := (hmax _ hq (plain_timed_nonatomic kind I φ)).trans hp
  exact (Nat.not_lt_of_ge hle) (plain_timed_above_upper c m kind I φ)

end STLTableau.Section4.Finiteness
