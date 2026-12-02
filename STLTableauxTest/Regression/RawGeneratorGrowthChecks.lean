/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Counterexamples.RawAtomicGrowth

namespace STLTableau.Section3.RawAccumulation
open STLTableau.Section4

/-- The formula is fixed; its admitted syntax does not depend on the budget. -/
example : (root Delayed.atom).MixedReady := root_ready (.atom _)
example : (root Delayed.atom).NormalizedReady := Delayed.root_normalized

/-- Every natural target is exceeded by the real successor clock count,
not just by numerically different fresh names in an unrelated state. -/
example (n : ℕ) :
    ∃ (p : Path Nat (ClosureState Nat Unit)) (s : ClosureState Nat Unit),
      p.run (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial) ∧
      p.accepting (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial) ∧
      p.fullTrace.holds (Delayed.signal n) (Delayed.partition n) (fun _ => 0)
        ⟨0, by simp [Delayed.partition_size]⟩ ∧ Occurs s p ∧
      n ≤ (Section3.TransitionForm.ofState s.generator).allClocks_finite.toFinset.card :=
  unbounded_successive_generators n

/-- The raw lower bound covers all ready literal runs, without Good,
separation, a selected fresh parameter or a quotient in its premises. -/
example (Q : Finset Nat) (p : Path Nat (ClosureState Nat Unit))
    (hfirst : p.firstState.generator = initial)
    (hp : p.accepting (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial))
    (hs : p.fullTrace.holds (Delayed.signal (Q.card + 1)) (Delayed.partition (Q.card + 1))
      (fun _ => 0) ⟨0, by simp [Delayed.partition_size]⟩) :
    ∃ s, Occurs s p ∧ ¬ s.form.allClocks ⊆ (Q : Set Nat) :=
  no_fixed_palette_for_state_forms Q p hfirst hp hs

/-- Non-vacuity: a genuine raw accepting run exists on the same counterexample signal. -/
example (Q : Finset Nat) :
    ∃ p : Path Nat (ClosureState Nat Unit),
      p.firstState.generator = initial ∧
      p.run (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial) ∧
      p.accepting (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial) ∧
      p.fullTrace.holds (Delayed.signal (Q.card + 1)) (Delayed.partition (Q.card + 1)) (fun _ => 0)
        ⟨0, by simp [Delayed.partition_size]⟩ ∧ RawGenerated.AllCertified p :=
  delayed_raw_accepting_exists (Q.card + 1)

/-- The obstruction holds for the actual printed atomic trace, without any
assumption on satisfaction of the erased non-atomic annotations. -/
example (Q : Finset Nat) (p : Path Nat (ClosureState Nat Unit))
    (hfirst : p.firstState.generator = initial)
    (hp : p.accepting (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial))
    (hs : (p.trace Generated.labels Generated.labels_finite).holds
      (Delayed.signal (Q.card + 1)) (Delayed.partition (Q.card + 1))
      (fun _ => 0) ⟨0, by simp [Delayed.partition_size]⟩) :
    ∃ s, Occurs s p ∧ ¬ s.form.allClocks ⊆ (Q : Set Nat) :=
  no_fixed_palette_for_atomic_state_forms Q p hfirst hp hs

end STLTableau.Section3.RawAccumulation
