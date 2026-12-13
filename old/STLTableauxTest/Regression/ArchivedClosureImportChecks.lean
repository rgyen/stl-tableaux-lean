/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableauxArchive.Closure.Catalogue.FaithfulFreshBranch
import STLTableauxArchive.Closure.AlphaStabilityTransport
import STLTableauxArchive.Closure.Residual.ResidualExpansionRanking
import STLTableauxArchive.Closure.Residual.FreshNormalization
import STLTableauxArchive.Closure.Residual.BranchTransitionForm

#check STLTableau.ExpansionRules.ExpansionPath.preserve
#check STLTableau.ExpansionRules.PExpansion.rankDecrease
#check STLTableau.ExpansionRules.PExpansion.preservesAllCurrentPredicates
#check STLTableau.SyntacticallySubsumed.next_incoming_agree
#check STLTableau.Section3.TransitionForm.AlphaEquivalent.underlyingFormulas
#check STLTableau.Section3.TransitionForm.exists_fresh_next
#check STLTableau.Section3.TransitionForm.alphaNext
#check STLTableau.Section3.StateForm.alphaReset
#check STLTableau.TransitionForm.exists_fresh_alpha
#check STLTableau.TransitionForm.exists_alpha_compatible_representatives
#check STLTableau.StateForm.satisfies_ofLocal
#check STLTableau.TransitionForm.toTransitionForm?
#check STLTableau.TransitionForm.InvariantAt
