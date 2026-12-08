/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Syntax.Judgements

/-! Clock permutations on interval predicates, resets and judgements. -/
namespace STLTableau

open scoped STL

namespace IntervalPredicate
variable {Clock Var : Type*}

def rename (e : Equiv.Perm Clock) : IntervalPredicate Clock Var → IntervalPredicate Clock Var
  | .plain φ => .plain φ
  | .upper c m op I φ => .upper (e c) m op I φ
  | .bounded c d m q op I φ => .bounded (e c) (e d) m q op I φ

end IntervalPredicate

namespace ClockResetSet
variable {Clock : Type*}

def rename (e : Equiv.Perm Clock) (Λ : ClockResetSet Clock) : ClockResetSet Clock where
  value c := Λ.value (e.symm c)
  finite_domain := (Λ.finite_domain.image e).subset (by
    rintro c ⟨a, ha⟩
    exact ⟨e.symm c, ⟨a, ha⟩, e.apply_symm_apply c⟩)

@[simp] theorem clocks_rename (e : Equiv.Perm Clock) (Λ : ClockResetSet Clock) :
    (Λ.rename e).clocks = e '' Λ.clocks := by
  ext c
  simp [clocks, rename]

theorem apply_rename (e : Equiv.Perm Clock) (Λ : ClockResetSet Clock)
    (α : ClockValuation Clock) :
    (Λ.rename e).apply α ∘ e = Λ.apply (α ∘ e) := by
  funext c
  simp [apply, rename]

end ClockResetSet

namespace Judgement
variable {Clock Var : Type*}

def rename (e : Equiv.Perm Clock) : Judgement Clock Var → Judgement Clock Var
  | .terminal => .terminal
  | .clock c r a => .clock (e c) r a
  | .leftMarker m => .leftMarker m
  | .predicate p => .predicate (p.rename e)
  | .next Ψ => .next (rename e Ψ)
  | .reset Λ Ψ => .reset (Λ.rename e) (rename e Ψ)
  | .conj Φ Ψ => .conj (rename e Φ) (rename e Ψ)


end Judgement

end STLTableau
