/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Syntax.Time.Interval

/-! Interior and left-endpoint splits and the strict-overlap union of marked intervals. -/

namespace STLTableau.MarkedInterval
open scoped STL

/-- Splitting a marked interval at a strict interior point, using complementary
markers at the cut, preserves its carrier. -/
theorem carrier_union_split_interior (L C R : ℝ) (l m r : Marker)
    (hLC : L < C) (hCR : C < R) :
    (⟨L, C, l, ¬ₘ m⟩ : MarkedInterval).carrier ∪
        (⟨C, R, m, r⟩ : MarkedInterval).carrier =
      (⟨L, R, l, r⟩ : MarkedInterval).carrier := by
  cases l <;> cases m <;> cases r <;>
    simp [carrier_eq, Marker.complement, hLC, hLC.le, hCR, hCR.le]

/-- At a degenerate left cut, the split is valid under the marker
compatibility used by the corrected form of Proposition 3.10 (2). -/
theorem carrier_union_split_left (L R : ℝ) (l m r : Marker)
    (hLR : L < R) (hmarker : m.Includes → l.Includes) :
    (⟨L, L, l, ¬ₘ m⟩ : MarkedInterval).carrier ∪
        (⟨L, R, m, r⟩ : MarkedInterval).carrier =
      (⟨L, R, l, r⟩ : MarkedInterval).carrier := by
  cases l <;> cases m <;> cases r <;>
    simp [carrier_eq, Marker.complement, Marker.Includes, hLR, hLR.le] at hmarker ⊢

/-- Union of two strictly overlapping marked intervals. The first interval
starts no later than the second; if they start together, the second left
marker may not include an endpoint excluded by the first. -/
theorem carrier_union_overlap (L A B R : ℝ) (l q m r : Marker)
    (hleft : L < A ∨ (L = A ∧ (m.Includes → l.Includes)))
    (hoverlap : A < B) (hright : B < R) :
    (⟨L, B, l, q⟩ : MarkedInterval).carrier ∪
        (⟨A, R, m, r⟩ : MarkedInterval).carrier =
      (⟨L, R, l, r⟩ : MarkedInterval).carrier := by
  ext x
  cases l <;> cases q <;> cases m <;> cases r <;>
    simp [carrier_eq, Marker.Includes] at hleft ⊢ <;> grind

end STLTableau.MarkedInterval
