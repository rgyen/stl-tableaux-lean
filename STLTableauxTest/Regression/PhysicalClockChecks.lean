/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Correctness.PhysicalRecognition
import STLTableaux.Closure.Counterexamples.RawAtomicGrowth

/-! The physical graph uses exactly two names per regular slot. Its control
states may still mention the symbolic shared name. Test actual edge labels. -/
namespace STLTableau.Section4.Compact
open Section3 Finiteness RawFiniteness
variable {Var : Type*} (X : Set Var) (φ : Formula Var)
local notation "G" => graph (Clock := ℕ) X φ

example : Nat.card ↥(G).clocks + (rootTemporalSignatures φ).card =
    Nat.card ↥(finiteTableau (Clock := ℕ) X φ).clocks := saved_names X φ

example : Nat.card ↥(G).clocks ≤ 2 * literalFormulaSize φ * formulaResolution φ ∧
    Nat.card ↥(G).states ≤ 2 ^ (372 * literalFormulaSize φ * formulaResolution φ + 14) :=
  ⟨total X φ, states⟩

example (s : ClosureState ℕ Var) (e : EdgeLabel ℕ)
    (h : (e, s) ∈ (G).initial ∨ ∃ t, (t, e, s) ∈ (G).edges)
    (u : SharedSpare.Sig φ) :
    let d := SharedSpare.D (Clock := ℕ) (root := φ) ⟨u, Fin.last _⟩
    (∀ g ∈ e.guards, g.clock ≠ d) ∧ d ∉ e.resets.clocks := by
  intro d
  have absent : d ∉ (G).clocks := by
    intro hd
    exact (Finset.mem_sdiff.mp (show d ∈ pool φ from hd)).2
      (Finset.mem_image.mpr ⟨u, Finset.mem_attach _ _, rfl⟩)
  obtain ⟨guards, resets⟩ := actual_support X φ s e h
  exact ⟨fun g hg eq => absent (eq ▸ guards g hg), fun hd => absent (resets hd)⟩

open Section3.RawAccumulation in
example (n : ℕ) :
    (graph (Clock := ℕ) Set.univ (root Delayed.atom)).recognizes
      Generated.labels_finite (Delayed.signal n) (Delayed.partition n) :=
  complete _ _ (root_ready (.atom _)) _ _ (Delayed.partition_stable n)
    (Delayed.initially_satisfied n)

end STLTableau.Section4.Compact
