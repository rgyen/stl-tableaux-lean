/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Expansion.BranchwisePotential

namespace STLTableau.Section3.ConcreteMixed
variable {Clock Var : Type*} [DecidableEq Clock]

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

end STLTableau.Section3.ConcreteMixed
