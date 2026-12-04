import STLTableaux.Finiteness.Derivation.Derivation

open STLTableau.Section4.Finiteness

#check RawBranch
#check RawBranch.sound
#check Resolve
#check Resolve.expandCtx
#check Resolve.Evaluated
#check Resolve.recover
#print axioms RawBranch.sound
#print axioms ACIdem.holds_iff
#print axioms Resolve.recover
#check Resolve.nonPredicate_recover
#check withBoundaryGuard
#print axioms Resolve.nonPredicate_recover
#print axioms withBoundaryGuard_holds

#check Resolve.expandSolo
#check FrozenOccurrence.check
#check StructuralEq
#check ACIdem.resetDistrib
#check ACIdem.resetUnused
#check ACIdem.resetNested
