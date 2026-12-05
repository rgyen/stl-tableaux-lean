import STLTableaux.Automata.Execution.HybridTrajectory

/-! Trajectory closure for the constant and unconstrained flows used in test automata. -/
namespace STLTableau.HybridFlow
variable {Mode Var : Type*}

theorem Closed.constant (inv : Set (Mode × (Var → ℝ))) :
    Closed (fun s _ v => v = s.2) inv := by
  apply Closed.of_rebase_add
  · intro q v a b r s first total
    exact total.trans first.symm
  · intro q v a b r s first second
    exact second.trans first

theorem Closed.unconstrained (inv : Set (Mode × (Var → ℝ))) :
    Closed (fun _ _ _ => True) inv :=
  Closed.of_rebase_add _ _ (by intros; trivial) (by intros; trivial)

run_elab do
  for name in #[``Closed.constant, ``Closed.unconstrained] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end STLTableau.HybridFlow
