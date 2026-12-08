import STLTableaux.Automata.Execution.WellBehaved

namespace STLTableau
variable {Var : Type*} {r : NNReal}

/-- Non-strict atomic truth immediately after the start extends to the
start of the SAME flow. Nothing is concluded about an earlier singleton. -/
theorem WellBehaved.atom_at_zero {γ : HybridFlow.Curve Var r} {φ : Formula Var}
    (hw : WellBehaved γ φ) (a : AtomicProposition Var) (ha : a.relation = .ge)
    (sub : Formula.IsSubformula (.atom a) φ) (hr : 0 < (r : ℝ))
    (body : ∀ u, 0 < u.val → a.Holds (γ u)) :
    a.Holds (γ ⟨0, by simp⟩) := by
  suffices nonneg : 0 ≤ a.function (fun i => γ ⟨0, by simp⟩ (a.arguments i)) by
    simpa [AtomicProposition.Holds, ha, RealRelation.Holds] using nonneg
  by_contra! negative
  obtain ⟨δ, hδ, close⟩ := Metric.continuousWithinAt_iff.mp (hw a sub ⟨0, by simp⟩)
    (-(a.function (fun i => γ ⟨0, by simp⟩ (a.arguments i)))) (by linarith)
  obtain ⟨u, positive, upper⟩ := exists_between (lt_min hδ hr)
  let v : Set.Icc (0 : ℝ) r := ⟨u, positive.le, (lt_min_iff.mp upper).2.le⟩
  have nonneg : 0 ≤ a.function (fun i => γ v (a.arguments i)) := by
    simpa [AtomicProposition.Holds, ha, RealRelation.Holds] using body v positive
  have distance : dist v (⟨0, by simp⟩ : Set.Icc (0 : ℝ) r) < δ := by
    change |u - 0| < δ
    simpa [abs_of_nonneg positive.le] using (lt_min_iff.mp upper).1
  have near := close (show v ∈ Set.Ici ⟨0, by simp⟩ from positive.le) distance
  rw [Real.dist_eq, abs_lt] at near
  linarith [near.2]

run_elab do
  for ax in ← Lean.collectAxioms ``WellBehaved.atom_at_zero do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "WellBehaved.atom_at_zero: unexpected axiom {ax}"

end STLTableau
