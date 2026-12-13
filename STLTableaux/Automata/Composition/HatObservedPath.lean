/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Automata.Composition.HatProduct

namespace STLTableau.HybridAutomaton
variable {Mode Label Var : Type*} (H : HybridAutomaton Mode Label Var)

/-- Retains the concrete curves that an extension of this path must follow. -/
inductive PhysicalPath : H.State → H.State → Type _
  | stop (a) : PhysicalPath a a
  | jump {a b c} (step : H.DiscreteStep a b) (tail : PhysicalPath b c) : PhysicalPath a c
  | flow {a b c r} (positive : 0 < r) (γ : HybridFlow.Curve Var r)
      (step : H.ContinuousStep a b r γ) (tail : PhysicalPath b c) : PhysicalPath a c

theorem physicalPath_of_finite {a b : H.State} (p : Relation.ReflTransGen H.FiniteStep a b) :
    Nonempty (H.PhysicalPath a b) := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨.stop _⟩
  | head step _ ih =>
    obtain ⟨tail⟩ := ih
    rcases step with jump | ⟨r, pos, γ, flow⟩
    · exact ⟨.jump jump tail⟩
    · exact ⟨.flow pos γ flow tail⟩

/-- Section 2 observes each positive system piece on its half-open duration.
Discrete steps consume no time. The coordinate map selects the system. -/
def PhysicalPath.Follows {V : Type*} {H : HybridAutomaton Mode Label Var}
    (system : V → Var) (σ : FiniteSignal V) {a b : H.State} :
    H.PhysicalPath a b → ℝ → Prop
  | .stop _, _ => True
  | .jump _ p, t => p.Follows system σ t
  | .flow (r := r) _ γ _ p, t =>
    (∀ (u : Set.Icc (0 : ℝ) r) (z : σ.Time), u.val < r → t + u.val = z.val →
      ∀ x, σ.value z x = γ u (system x)) ∧ p.Follows system σ (t + r)

end STLTableau.HybridAutomaton

namespace STLTableau.Section4.Tableau
open HybridAutomaton
variable {Clock Var State Mode Label : Type*} {T : Tableau Clock Var State}
variable {H : HybridAutomaton Mode Label Var} {h : T.TranslationReady} {τ : ℝ}
local notation "A" => T.hatAutomaton h τ
local notation "B" => T.hatProduct H h τ
local notation "right" => H.rightStateOn A T.hatSystemName T.hatMonitorName

/-- The agreed fixed-horizon system continuation property, stated on actual
product paths and only their system coordinates. -/
def HatSystemExtends (T : Tableau Clock Var State) (H : HybridAutomaton Mode Label Var)
    (h : T.TranslationReady) (τ : ℝ) : Prop :=
  ∀ (a b : (T.hatProduct H h τ).State), a.val ∈ (T.hatProduct H h τ).initial →
    b.val.1.2 = T.hatGoal →
    ∀ p : (T.hatProduct H h τ).PhysicalPath a b,
      ∃ σ : FiniteSignal Var, σ.horizon = τ ∧ H.IsPrelimTrajectory σ ∧
      p.Follows (leftVar T.hatSystemName T.hatMonitorName) σ 0

def hatTime (a : (A).State) := T.hatOld a.val.2 T.globalClock

variable {σ : FiniteSignal Var}

/-- A monitor flow, including an empty residence if its duration is zero. -/
structure HatBlock (σ : FiniteSignal Var) (a b : (A).State) where
  duration : NNReal
  curve : HybridFlow.Curve T.HatVar duration
  step : (A).ContinuousStep a b duration curve
  observe : ∀ (u : Set.Icc (0 : ℝ) duration) (z : σ.Time), u.val < duration →
    hatTime a + u.val = z.val → ∀ x : T.realVariables, σ.value z x.val = curve u (.inl (.inl x))

namespace HatBlock
variable {a b c : (T.hatAutomaton h τ).State}

theorem clock (f : HatBlock σ a b) (k : T.clocks ⊕ Bool) :
    b.val.2 (T.hatClock k) = a.val.2 (T.hatClock k) + f.duration := by
  have eq := ((f.step.2.2.2 ⟨f.duration, le_rfl.trans f.duration.coe_nonneg, le_rfl⟩).1 k)
  rwa [f.step.2.2.1] at eq

theorem time (f : HatBlock σ a b) : hatTime b = hatTime a + f.duration := f.clock (.inr false)

def empty (a : (A).State) : HatBlock σ a a where
  duration := 0
  curve := fun _ => a.val.2
  step := by
    refine ⟨rfl, rfl, rfl, fun u => ⟨fun k => ?_, a.property⟩⟩
    have zero : u.val = 0 := le_antisymm u.property.2 u.property.1
    exact (add_eq_left.mpr zero).symm
  observe := fun u _ lt => False.elim ((not_lt_of_ge u.property.1) lt)

noncomputable def concat (f : HatBlock σ a b) (g : HatBlock σ b c) : HatBlock σ a c where
  duration := f.duration + g.duration
  curve := ContinuousStep.concatCurve f.duration g.duration f.curve g.curve
  step := f.step.concat g.step
  observe := by
    intro u z lt atTime x
    have join : f.curve ⟨f.duration, by simp⟩ = g.curve ⟨0, by simp⟩ :=
      f.step.2.2.1.trans g.step.2.1.symm
    by_cases early : u.val < f.duration
    · let v : Set.Icc (0 : ℝ) f.duration := ⟨u.val, u.property.1, early.le⟩
      exact (f.observe v z early atTime x).trans
        (congrFun (ContinuousStep.concatCurve_left _ _ f.curve g.curve v) _).symm
    · have bound := u.property.2
      push_cast at bound lt
      let v : Set.Icc (0 : ℝ) g.duration := ⟨u.val - f.duration, by constructor <;> linarith⟩
      have obs := g.observe v z (by change _ - _ < _; linarith)
        (by change hatTime b + (_ - _) = _; linarith [f.time]) x
      have eq := ContinuousStep.concatCurve_right _ _ f.curve g.curve join v
      refine obs.trans ((congrFun eq _).symm.trans ?_)
      apply congrArg (fun t => ContinuousStep.concatCurve f.duration g.duration f.curve g.curve t _)
      apply Subtype.ext
      change _ + (_ - _) = _
      ring

end HatBlock

/-- Consecutive flows have been joined; each remaining separator is an
actual monitor edge. No partition or tableau witness occurs in this type. -/
inductive HatSegments (σ : FiniteSignal Var) : (A).State → Prop
  | goal {a} (done : a.val.1 = T.hatGoal) : HatSegments σ a
  | cons {a b c} (f : HatBlock σ a b) (jump : (A).DiscreteStep b c)
      (tail : HatSegments σ c) : HatSegments σ a

private theorem prependBlock {a b : (A).State} (f : HatBlock σ a b) (p : HatSegments σ b) :
    HatSegments σ a := by
  cases p with
  | goal done => exact .goal (f.step.1.trans done)
  | cons g j tail => exact .cons (f.concat g) j tail

theorem segments_of_physical {a b : (B).State} (p : (B).PhysicalPath a b)
    (done : b.val.1.2 = T.hatGoal)
    (obs : p.Follows (leftVar T.hatSystemName T.hatMonitorName) σ (hatTime (right a))) :
    HatSegments σ (right a) := by
  induction p with
  | stop => exact .goal done
  | @jump a b c step tail ih =>
    rcases H.parallelOn_step_right A T.hatSystemName T.hatMonitorName step with live | idle
    · obtain ⟨k, src, dst, j⟩ := live
      have time : hatTime (right b) = hatTime (right a) := j.2.2.2.2.2.1
      exact .cons (.empty _) ⟨k, src, dst, j⟩ (ih done (time.symm ▸ obs))
    · exact idle ▸ ih done (idle ▸ obs)
  | @flow a b c r pos γ step tail ih =>
    have mon := H.parallelOn_continuous_right A T.hatSystemName T.hatMonitorName step
    let f : HatBlock σ (right a) (right b) :=
      ⟨r, _, mon, fun u z lt atTime x => obs.1 u z lt atTime x.val⟩
    exact prependBlock f (ih done (f.time.symm ▸ obs.2))

end STLTableau.Section4.Tableau
