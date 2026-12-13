/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.Bounds.EndpointTraceEstimates

open STLTableau.Section4.Finiteness.RightClockAge

#check finite_bounded_endpointAlong
#check unbounded_bounded_endpointAlong
#check trace_endpoint_preserved
#print axioms finite_bounded_endpointAlong
#print axioms unbounded_bounded_endpointAlong
#print axioms trace_endpoint_preserved

#check endpoint_left_reset
#check right_age_after_next_left_reset
#check endpoint_after_next_left_reset
