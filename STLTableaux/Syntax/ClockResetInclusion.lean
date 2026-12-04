/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Syntax.Judgements

/-! Inclusion, consistency and clock support of reset assignments. -/
namespace STLTableau

open scoped STL

namespace ClockResetSet

variable {Clock : Type*}

/-- Inclusion of reset graphs; in particular, common clocks have the same
assigned value.  This is the `Λ₁ ⊆ Λ₂` used in syntactic subsumption. -/
def Subset (Λ₁ Λ₂ : ClockResetSet Clock) : Prop :=
  ∀ c a, Λ₁.value c = some a → Λ₂.value c = some a

theorem subset_union_left (Λ₁ Λ₂ : ClockResetSet Clock) :
    Λ₁.Subset (Λ₁.union Λ₂) := by
  intro c a h
  simp [union, h]

theorem subset_union_right (Λ₁ Λ₂ : ClockResetSet Clock)
    (hcon : Λ₁.Consistent Λ₂) : Λ₂.Subset (Λ₁.union Λ₂) := by
  intro c b h₂
  cases h₁ : Λ₁.value c with
  | none =>
      change (match Λ₁.value c with
        | some a => some a
        | none => Λ₂.value c) = some b
      rw [h₁]
      exact h₂
  | some a =>
      have hab := hcon c a b h₁ h₂
      change (match Λ₁.value c with
        | some a => some a
        | none => Λ₂.value c) = some b
      rw [h₁, hab]

theorem clocks_union (Λ₁ Λ₂ : ClockResetSet Clock) :
    (Λ₁.union Λ₂).clocks = Λ₁.clocks ∪ Λ₂.clocks := by
  ext c
  constructor
  · rintro ⟨a, ha⟩
    cases h₁ : Λ₁.value c with
    | some b => exact Or.inl ⟨b, h₁⟩
    | none =>
        right
        refine ⟨a, ?_⟩
        change (match Λ₁.value c with
          | some a => some a
          | none => Λ₂.value c) = some a at ha
        rw [h₁] at ha
        exact ha
  · rintro (hc | hc)
    · obtain ⟨a, ha⟩ := hc
      refine ⟨a, ?_⟩
      change (match Λ₁.value c with
        | some a => some a
        | none => Λ₂.value c) = some a
      rw [ha]
    · obtain ⟨a, ha⟩ := hc
      cases h₁ : Λ₁.value c with
      | some b =>
          refine ⟨b, ?_⟩
          change (match Λ₁.value c with
            | some a => some a
            | none => Λ₂.value c) = some b
          rw [h₁]
      | none =>
          refine ⟨a, ?_⟩
          change (match Λ₁.value c with
            | some a => some a
            | none => Λ₂.value c) = some a
          rw [h₁]
          exact ha

theorem clocks_mono {Λ₁ Λ₂ : ClockResetSet Clock} (h : Λ₁.Subset Λ₂) :
    Λ₁.clocks ⊆ Λ₂.clocks := by
  rintro c ⟨a, ha⟩
  exact ⟨a, h c a ha⟩

theorem consistent_of_disjoint {Clock : Type*} {Λ Γ : ClockResetSet Clock}
    (h : Disjoint Λ.clocks Γ.clocks) : Λ.Consistent Γ := by
  intro c a b ha hb
  exact (Set.disjoint_left.1 h ⟨a, ha⟩ ⟨b, hb⟩).elim

end ClockResetSet

variable {Clock : Type*}

theorem ClockResetSet.eq_of_subset_of_clocks_eq
    {Λ₁ Λ₂ : ClockResetSet Clock} (hsub : Λ₁.Subset Λ₂)
    (hclocks : Λ₁.clocks = Λ₂.clocks) : Λ₁ = Λ₂ := by
  cases Λ₁ with
  | mk value₁ finite₁ =>
      cases Λ₂ with
      | mk value₂ finite₂ =>
          congr 1
          funext c
          cases h₁ : value₁ c with
          | some a =>
              exact (hsub c a h₁).symm
          | none =>
              cases h₂ : value₂ c with
              | none => rfl
              | some a =>
                  exfalso
                  have hc₂ : c ∈ (ClockResetSet.mk value₂ finite₂).clocks := ⟨a, h₂⟩
                  have hc₁ : c ∈ (ClockResetSet.mk value₁ finite₁).clocks := by
                    rw [hclocks]
                    exact hc₂
                  obtain ⟨b, hb⟩ := hc₁
                  change value₁ c = some b at hb
                  rw [h₁] at hb
                  cases hb

end STLTableau
