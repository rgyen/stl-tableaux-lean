/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.TruthOriginBoundary

open STLTableau.Section4.Finiteness.TruthPartitionIntervals

#check exists_truthBlock_of_true_origin
#check blockOf_unique
#check truthBlockOf_adjacent
#print axioms truthBlockOf_adjacent

#check false_point_separates
#print axioms false_point_separates

#check source_iff_sameTruthBlock
#print axioms source_iff_sameTruthBlock
