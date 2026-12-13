import STLTableauxArchive.Closure.Normalization.FaithfulAlphaNormalization
import STLTableaux.Closure.Normalization.ResetCompatibility

namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace TransitionForm

theorem AlphaEquivalent.current_guards {F G : TransitionForm Clock Var}
    (h : AlphaEquivalent F G) : F.current.guards = G.current.guards := by
  induction h with
  | refl => rfl
  | outer => rfl
  | next => rfl
  | symm h ih => exact ih.symm
  | trans h g ih ig => exact ih.trans ig

end TransitionForm
end STLTableau.Section3
