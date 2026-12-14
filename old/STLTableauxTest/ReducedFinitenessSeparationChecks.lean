/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Counterexamples.RawAtomicGrowth
import STLTableauxArchive.Finiteness.FiniteTableau

/-! The raw accumulation counterexample does not refute the paper's reduced
finite tableau. Both facts hold on the exact same signal and stable partition.
The fixed palette below depends only on the fixed root formula. -/
namespace STLTableau.Section4.Finiteness
open Section3
open Section3.RawAccumulation

example (n : ℕ) :
    (finiteTableau (Clock := Nat) Set.univ (root Delayed.atom)).recognizes
      Generated.labels_finite (Delayed.signal n) (Delayed.partition n) :=
  finiteTableau_complete Set.univ (root Delayed.atom) (root_ready (.atom _))
    (Delayed.signal n) (Delayed.partition n)
    (Delayed.partition_stable n) (Delayed.initially_satisfied n)

/-- The same fixed formula, same fixed palette and same partition distinguish
raw minimal closures from the reduced finite tableau. No partition change
is needed for the positive reduced-finiteness conclusion. -/
example :
    let Q := PrivateTriples.finiteRootClocks (Clock := Nat) (root Delayed.atom)
    let n := Q.card + 1
    (finiteTableau (Clock := Nat) Set.univ (root Delayed.atom)).recognizes
      Generated.labels_finite (Delayed.signal n) (Delayed.partition n) ∧
    (∀ p : Path Nat (ClosureState Nat Unit),
      p.run (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial) →
      p.accepting (Generated.closureTableau ConcreteMixed.catalogue Set.univ Set.univ initial) →
      (p.trace Generated.labels Generated.labels_finite).holds
        (Delayed.signal n) (Delayed.partition n) (fun _ => 0)
        ⟨0, by simp [Delayed.partition_size]⟩ →
      ∃ s, Occurs s p ∧ ¬ s.form.allClocks ⊆ (Q : Set Nat)) := by
  dsimp only
  constructor
  · exact finiteTableau_complete Set.univ (root Delayed.atom) (root_ready (.atom _)) _ _
      (Delayed.partition_stable _) (Delayed.initially_satisfied _)
  · intro p hrun hacc htrace
    exact no_fixed_palette_for_atomic_state_forms _ p hrun.2.2.1 hacc htrace

end STLTableau.Section4.Finiteness
