import STLTableaux.Automata.Translation.InitialTerminalSupport

open STLTableau.Section4.Finiteness

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``normalize_noCurrentTerminal,
      ``finite_branch_noCurrentTerminal,
      ``infinite_branch_noCurrentTerminal,
      ``RawBranch.noCurrentTerminal,
      ``ACIdem.noCurrentTerminal_iff,
      ``noCurrentTerminal_withBoundaryGuard,
      ``Resolve.noCurrentTerminal,
      ``mixed_branch_no_terminal] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
