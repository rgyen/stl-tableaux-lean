/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.Bounds.EndpointTraceEstimates
import STLTableauxArchive.Finiteness.Bounds.TraceEndpointSupport

open STLTableau.Section4.Finiteness.RightClockContext

#check freshFor_context_endpointAlong
#check owned_bounded_endpointAlong
#print axioms freshFor_context_endpointAlong

#check freshFor_excludes_context_reset
#check noRightReset_iff_not_resetNames
#check freshFor_context_noRightReset
#print axioms freshFor_excludes_context_reset
#print axioms noRightReset_iff_not_resetNames
