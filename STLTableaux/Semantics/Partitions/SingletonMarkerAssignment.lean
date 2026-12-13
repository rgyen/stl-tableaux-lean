import STLTableaux.Semantics.Partitions.SingletonBoundaryPartition

/-! Marker choice for the raw half-open/singleton assignment.
The marker after a singleton is open; every other left marker is closed.
This is a geometric construction, not a reachability invariant. -/
namespace STLTableau.IntervalPartition

noncomputable def singletonMarkers {n : ℕ} (b : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : Marker :=
  if hj : 0 < j.val then
    if b ⟨j.val - 1, by omega⟩ = b j then ○ else ●
  else ●

@[simp] theorem singletonMarkers_first {n : ℕ} (b : Fin (n + 1) → ℝ) :
    singletonMarkers b ⟨0, by omega⟩ = ● := by simp [singletonMarkers]

theorem singletonMarkers_succ {n : ℕ} (b : Fin (n + 1) → ℝ) (i : Fin n) :
    singletonMarkers b ⟨i.val + 1, by omega⟩ =
      if b ⟨i.val, by omega⟩ = b ⟨i.val + 1, by omega⟩ then ○ else ● := by
  simp [singletonMarkers]

/-- Adjacent zero-width pieces cannot both own the same point. -/
def IsolatedSingletons {n : ℕ} (b : Fin (n + 1) → ℝ) : Prop :=
  ∀ (i : Fin n) (hi : i.val + 1 < n),
    b ⟨i.val, by omega⟩ = b ⟨i.val + 1, by omega⟩ →
    b ⟨i.val + 1, by omega⟩ ≠ b ⟨i.val + 2, by omega⟩

theorem singletonMarkers_compatible {n : ℕ} (b : Fin (n + 1) → ℝ)
    (hisolated : IsolatedSingletons b) : SingletonCompatible b (singletonMarkers b) := by
  intro i hi
  constructor
  · by_cases hipos : 0 < i.val
    · have hprev : b ⟨i.val - 1, by omega⟩ ≠ b ⟨i.val, by omega⟩ := by
        intro he
        let j : Fin n := ⟨i.val - 1, by omega⟩
        have hj : j.val + 1 = i.val := by dsimp [j]; omega
        have hbad := hisolated j (by omega)
        have hidx : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) = ⟨i.val, by omega⟩ := Fin.ext hj
        have hidx' : (⟨j.val + 2, by omega⟩ : Fin (n + 1)) =
            ⟨i.val + 1, by omega⟩ := Fin.ext (by change j.val + 2 = i.val + 1; omega)
        rw [hidx, hidx'] at hbad
        exact hbad he hi
      simp [singletonMarkers, hipos, hprev]
    · have hz : i.val = 0 := by omega
      simp [singletonMarkers, hz]
  · rw [singletonMarkers_succ, if_pos hi]

theorem singletonMarkers_right {n : ℕ} (b : Fin (n + 1) → ℝ) (i : Fin n)
    (hi : b ⟨i.val, by omega⟩ ≠ b ⟨i.val + 1, by omega⟩) :
    singletonMarkers b ⟨i.val + 1, by omega⟩ = ● := by
  rw [singletonMarkers_succ, if_neg hi]

/-- The last boundary is excluded from the prefix domain. Its singleton, if
observed at an early stop, is appended separately by `appendPointSuffix`. -/
theorem singletonMarkers_last {n : ℕ} (b : Fin (n + 1) → ℝ)
    (hlast : ∀ i : Fin n, i.val + 1 = n →
      b ⟨i.val, by omega⟩ ≠ b ⟨i.val + 1, by omega⟩) :
    singletonMarkers b ⟨n, by omega⟩ = ● := by
  by_cases hn : n = 0
  · subst n
    exact singletonMarkers_first b
  · let i : Fin n := ⟨n - 1, by omega⟩
    have he : i.val + 1 = n := by dsimp [i]; omega
    have hidx : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext he
    rw [← hidx]
    exact singletonMarkers_right b i (hlast i he)

end STLTableau.IntervalPartition
