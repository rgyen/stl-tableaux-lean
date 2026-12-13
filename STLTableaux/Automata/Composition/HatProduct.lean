/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Automata.Translation.HatAutomaton

namespace STLTableau.Section4.Tableau
open HybridAutomaton
variable {Clock Var State Mode Label : Type*} {T : Tableau Clock Var State}
variable {H : HybridAutomaton Mode Label Var} {h : T.TranslationReady} {τ : ℝ}
local notation "A" => T.hatAutomaton h τ
local notation "B" => T.hatProduct H h τ
local notation "left" => H.leftStateOn A T.hatSystemName T.hatMonitorName
local notation "right" => H.rightStateOn A T.hatSystemName T.hatMonitorName

def hatJoinValue (T : Tableau Clock Var State) (v : Var → ℝ) (w : T.HatVar → ℝ)
    (x : JoinedVar T.hatSystemName T.hatMonitorName) : ℝ :=
  match x.val with
  | .inl (.inl y) => v y
  | .inl (.inr c) => w (.inl (.inr c))
  | .inr d => w (.inr d)

theorem hatJoinValue_right (v : Var → ℝ) (w : T.HatVar → ℝ)
    (same : ∀ x : T.realVariables, v x.val = w (.inl (.inl x))) :
    T.hatJoinValue v w ∘ rightVar T.hatSystemName T.hatMonitorName = w := by
  funext x
  rcases x with (x | c) | d
  · exact same x
  · rfl
  · rfl

def hatJoin (s : H.State) (m : (A).State)
    (same : ∀ x : T.realVariables, s.val.2 x.val = m.val.2 (.inl (.inl x))) : (B).State := by
  refine ⟨((s.val.1, m.val.1), T.hatJoinValue s.val.2 m.val.2), s.property, ?_⟩
  change (_, T.hatJoinValue _ _ ∘ _) ∈ (A).invariant
  rw [hatJoinValue_right _ _ same]
  exact m.property

@[simp] theorem hatJoin_left (s : H.State) (m : (A).State) (same) :
    left (hatJoin s m same) = s := rfl

@[simp] theorem hatJoin_right (s : H.State) (m : (A).State) (same) :
    right (hatJoin s m same) = m :=
  Subtype.ext (Prod.ext rfl (hatJoinValue_right _ _ same))

theorem hat_join_flow {s t : H.State} {m n : (A).State} {a b} {r : NNReal}
    {γ : HybridFlow.Curve Var r} {δ : HybridFlow.Curve T.HatVar r}
    (sys : H.ContinuousStep s t r γ) (mon : (A).ContinuousStep m n r δ)
    (same : ∀ u (x : T.realVariables), γ u x.val = δ u (.inl (.inl x))) :
    (B).ContinuousStep (hatJoin s m a) (hatJoin t n b) r
      (fun u => T.hatJoinValue (γ u) (δ u)) := by
  apply (H.parallelOn_continuous_iff A T.hatSystemName T.hatMonitorName).2
  refine ⟨sys, ?_⟩
  have eq : (fun u x => T.hatJoinValue (γ u) (δ u) (rightVar _ _ x)) = δ :=
    funext fun u => hatJoinValue_right _ _ (same u)
  rw [eq, hatJoin_right, hatJoin_right]
  exact mon

theorem hat_join_jump {s t : H.State} {m n : (A).State} {a b}
    (sys : s = t ∨ H.DiscreteStep s t) (mon : (A).DiscreteStep m n) :
    (B).DiscreteStep (hatJoin s m a) (hatJoin t n b) := by
  apply (H.parallelOn_discrete_iff A T.hatSystemName T.hatMonitorName _ _).2
  simp only [hatJoin_left, hatJoin_right]
  obtain ⟨l, src, dst, jump⟩ := mon
  have leq : l.val = (m.val.1, l.val.2.1, n.val.1) := Prod.ext src (Prod.ext rfl dst)
  rcases sys with rfl | ⟨k, ks, kt, kj⟩
  · exact ⟨none, some l.val.2.1, by simp, rfl, leq ▸ l.property, rfl, l, leq, jump⟩
  · have keq : k.val = (s.val.1, k.val.2.1, t.val.1) := Prod.ext ks (Prod.ext rfl kt)
    exact ⟨some k.val.2.1, some l.val.2.1, by simp, keq ▸ k.property, leq ▸ l.property,
      ⟨k, keq, kj⟩, l, leq, jump⟩

/-- Induction over actual product jumps at one instant. -/
theorem hat_zero_chain {a b : (B).State}
    (path : Relation.ReflTransGen (B).DiscreteStep a b) (zero : (right a).val.2 T.hatDwell = 0) :
    (right b).val.2 T.hatDwell = 0 ∧ ∀ x : T.realVariables,
      (left b).val.2 x.val = (left a).val.2 x.val := by
  induction path with
  | refl => exact ⟨zero, fun _ => rfl⟩
  | tail _ step ih =>
    rcases H.parallelOn_step_right A T.hatSystemName T.hatMonitorName step with live | idle
    · obtain ⟨_, _, _, j⟩ := live
      exact ⟨j.2.2.2.2.1, fun x => (j.2.2.2.2.2.2 ih.1 x).trans (ih.2 x)⟩
    · have eq := congrArg (fun s : (A).State => s.val.2) idle
      exact ⟨(congrFun eq _).symm.trans ih.1, fun x =>
        (congrFun eq (.inl (.inl x))).symm.trans (ih.2 x)⟩

end STLTableau.Section4.Tableau
