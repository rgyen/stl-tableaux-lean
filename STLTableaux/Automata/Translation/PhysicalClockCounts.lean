/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Correctness.PhysicalTableau
import STLTableaux.Automata.Translation.HatAutomaton

/-! Counts for actual automata. The system and monitor share the real
variables, so the system dimension is added only once in the product. -/
namespace STLTableau.Section4.Compact.HA
open Section3 Finiteness HybridAutomaton Tableau
variable {Clock Var State Mode Label : Type*}

noncomputable def coordinates (_ : HybridAutomaton Mode Label Var) : ℕ := Nat.card Var
noncomputable def modes (_ : HybridAutomaton Mode Label Var) : ℕ := Nat.card Mode

/-- The exact union of names in the product includes every system variable
and precisely the tableau coordinates, global clock and dwell clock. -/
def allNames (T : Tableau Clock Var State) :
    JoinedVar T.hatSystemName T.hatMonitorName ≃ T.HatName := by
  apply Equiv.subtypeUnivEquiv
  rintro ((x | c) | d)
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨.inl (.inr c), rfl⟩
  · exact Or.inr ⟨.inr d, rfl⟩

theorem shared (T : Tableau Clock Var State) (x : T.realVariables) :
    leftVar T.hatSystemName T.hatMonitorName x.val =
      rightVar T.hatSystemName T.hatMonitorName (.inl (.inl x)) := rfl

theorem private_clocks (T : Tableau Clock Var State) :
    Function.Injective (fun c => rightVar T.hatSystemName T.hatMonitorName (T.hatClock c)) ∧
    ∀ c x, rightVar T.hatSystemName T.hatMonitorName (T.hatClock c) ≠
      leftVar T.hatSystemName T.hatMonitorName x := by
  constructor
  · have inj : Function.Injective T.hatClock := by
      rintro (a | b) (c | d) h
      · exact congrArg Sum.inl (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h)))
      · cases d <;> cases h
      · cases b <;> cases h
      · cases b <;> cases d <;> first | rfl | cases h
    intro a b h
    exact inj (T.hatMonitorName.injective (congrArg Subtype.val h))
  · rintro (c | b) x he
    · cases he
    · cases b <;> cases he

private theorem one : Nat.card Unit = 1 := by rw [Nat.card_eq_fintype_card]; rfl
private theorem two : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; rfl

theorem dimensions (T : Tableau Clock Var State) (h : T.TranslationReady)
    (H : HybridAutomaton Mode Label Var) (τ : ℝ) :
    coordinates (T.canonicalAutomaton h τ) = Nat.card ↥T.realVariables + Nat.card ↥T.clocks + 1 ∧
    coordinates (T.hatAutomaton h τ) = Nat.card ↥T.realVariables + Nat.card ↥T.clocks + 2 ∧
    coordinates (T.hatProduct H h τ) = Nat.card Var + Nat.card ↥T.clocks + 2 ∧
    modes (T.canonicalAutomaton h τ) = Nat.card ↥T.states ∧
    modes (T.hatAutomaton h τ) = 2 * Nat.card ↥T.states + 2 := by
  letI := H.variables_finite
  letI := h.variables_finite.to_subtype
  letI := h.clocks_finite.to_subtype
  letI := h.states_finite.to_subtype
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change Nat.card (↥T.realVariables ⊕ (↥T.clocks ⊕ Unit)) = _
    rw [Nat.card_sum, Nat.card_sum, one, Nat.add_assoc]
  · change Nat.card ((↥T.realVariables ⊕ (↥T.clocks ⊕ Unit)) ⊕ Unit) = _
    rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, one]
    omega
  · change Nat.card (JoinedVar T.hatSystemName T.hatMonitorName) = _
    rw [Nat.card_congr (allNames T)]
    change Nat.card ((Var ⊕ (↥T.clocks ⊕ Unit)) ⊕ Unit) = _
    rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, one]
    omega
  · change Nat.card ((↥T.states × Bool) ⊕ Bool) = _
    rw [Nat.card_sum, Nat.card_prod, two, Nat.mul_comm]

variable [DecidableEq Clock] [Infinite Clock]
variable (X : Set Var) (root : Formula Var)
local notation "G" => graph (Clock := Clock) X root

noncomputable def budget (φ : Formula Var) : ℕ :=
  2 * literalFormulaSize φ * formulaResolution φ

/-- Count the coordinates of the constructed HAs, including the timing overhead. -/
theorem physical_bounds (h : (G).TranslationReady) (H : HybridAutomaton Mode Label Var) (τ : ℝ) :
    coordinates ((G).canonicalAutomaton h τ) ≤ Nat.card ↥X + budget root + 1 ∧
    coordinates ((G).hatAutomaton h τ) ≤ Nat.card ↥X + budget root + 2 ∧
    coordinates ((G).hatProduct H h τ) ≤ Nat.card Var + budget root + 2 ∧
    modes ((G).canonicalAutomaton h τ) ≤
      2 ^ (372 * literalFormulaSize root * formulaResolution root + 14) ∧
    modes ((G).hatAutomaton h τ) ≤
      2 * 2 ^ (372 * literalFormulaSize root * formulaResolution root + 14) + 2 := by
  obtain ⟨a, b, c, d, e⟩ := dimensions _ h H τ
  rw [a, b, c, d, e]
  have hc : Nat.card ↥(G).clocks ≤ budget root := total X root
  have count := states (Clock := Clock) (X := X) (root := root)
  have hx : (G).realVariables = X := rfl
  rw [hx]
  exact ⟨by omega, by omega, by omega, count, by omega⟩

/-- The gain survives both timing clocks and shared-variable composition. -/
theorem exact_saving (h : (G).TranslationReady)
    (ho : (RawFiniteness.finiteTableau (Clock := Clock) X root).TranslationReady)
    (H : HybridAutomaton Mode Label Var) (τ : ℝ) :
    let O := RawFiniteness.finiteTableau (Clock := Clock) X root
    let k := (rootTemporalSignatures root).card
    coordinates ((G).canonicalAutomaton h τ) + k = coordinates (O.canonicalAutomaton ho τ) ∧
    coordinates ((G).hatAutomaton h τ) + k = coordinates (O.hatAutomaton ho τ) ∧
    coordinates ((G).hatProduct H h τ) + k = coordinates (O.hatProduct H ho τ) := by
  obtain ⟨a, b, c, _⟩ := dimensions _ h H τ
  obtain ⟨d, e, f, _⟩ := dimensions _ ho H τ
  dsimp only
  rw [a, b, c, d, e, f, show (G).realVariables =
    (RawFiniteness.finiteTableau (Clock := Clock) X root).realVariables from rfl]
  have hs := saved_names (Clock := Clock) X root
  omega
end STLTableau.Section4.Compact.HA
