/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Syntax.Judgements

/-! Specializations of clock atomicity to individual comparison symbols. -/

namespace STLTableau.Judgement

open scoped STL

variable {Clock Var : Type*}

@[simp] theorem atomic_clock_ge (c : Clock) (a : NNReal) :
    IsAtomic (c ≥ᶜ a : Judgement Clock Var) := trivial

@[simp] theorem atomic_clock_gt (c : Clock) (a : NNReal) :
    IsAtomic (c >ᶜ a : Judgement Clock Var) := trivial

@[simp] theorem atomic_clock_eq (c : Clock) (a : NNReal) :
    IsAtomic (c =ᶜ a : Judgement Clock Var) := trivial

@[simp] theorem atomic_clock_lt (c : Clock) (a : NNReal) :
    IsAtomic (c <ᶜ a : Judgement Clock Var) := trivial

@[simp] theorem atomic_clock_le (c : Clock) (a : NNReal) :
    IsAtomic (c ≤ᶜ a : Judgement Clock Var) := trivial

end STLTableau.Judgement
