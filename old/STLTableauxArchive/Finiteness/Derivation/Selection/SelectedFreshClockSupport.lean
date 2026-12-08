/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Finiteness.Derivation.Selection.SelectedClockSupport

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}
variable [DecidableEq Clock]

private theorem ordinary_input_support
    {E : Set (Predicate Clock Var)} {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    {owned : OwnedPending J R W} (choice : OrdinaryChoice E owned) :
    inputClockSupport (ordinarySelectedInput R (choice.left++choice.right) choice.B
      (foldCurrent ((choice.left++choice.right).map Local.toJudgement ++ owned.nextInputs.map Section3.Judgement.next)))
      choice.childR ⊆ inputClockSupport J R ∪ {choice.x} := by
  apply choice.input_clock_support_branch.trans
  intro c hc
  rcases hc with hc | hc
  · exact Or.inl hc
  · rcases choice.branch.syntaxClocks_subset_source_union_singleton choice.x choice.reset_support hc with hs | hf
    · have hp : Local.predicate choice.p ∈ owned.locals := by rw [choice.split]; simp
      exact Or.inl (Or.inl (owned.local_clock_support hp hs))
    · exact Or.inr hf

/-- One name is budgeted for each actual raw expansion, even when its chosen
branch does not use that name. Boundary replacement itself adds no name. -/
noncomputable def SelectedTree.freshClocks
    {E : Set (Predicate Clock Var)} {U : Set Clock}
    {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    {owned : OwnedPending J R W} {H Er : MixedJ Clock Var}
    (T : SelectedTree E U owned H Er) : List Clock :=
  match T with
  | .zero _ _ => []
  | .ordinary _ choice tail => choice.x :: tail.freshClocks
  | .required _ _ tail => tail.freshClocks
  | .optional _ _ upper _ tail => upper.x :: tail.freshClocks

omit [DecidableEq Clock] in
private theorem cons_lift {A B : Set Clock} {x : Clock} {xs : List Clock}
    (h : B⊆A∪{x}) : B∪{c | c∈xs} ⊆ A∪{c | c∈x::xs} := by
  intro c hc
  rcases hc with hc | hc
  · rcases h hc with hc | hc
    · exact Or.inl hc
    · exact Or.inr (List.mem_cons.2 (Or.inl hc))
  · exact Or.inr (List.mem_cons_of_mem _ hc)

/-- Both literal outputs of THIS tree have bounded full syntax support,
including current/next guards, reset bindings and retained annotations. -/
theorem SelectedTree.syntax_clock_support
    {E : Set (Predicate Clock Var)} {U : Set Clock}
    {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    {owned : OwnedPending J R W} {H Er : MixedJ Clock Var}
    (T : SelectedTree E U owned H Er) :
    syntaxClocks H ⊆ inputClockSupport J R ∪ {c | c∈T.freshClocks} ∧
      syntaxClocks Er ⊆ inputClockSupport J R ∪ {c | c∈T.freshClocks} := by
  induction T with
  | zero owned hz =>
      simp only [SelectedTree.freshClocks,List.not_mem_nil,Set.setOf_false,Set.union_empty]
      exact ⟨owned.canonical_clock_support,owned.canonical_clock_support⟩
  | ordinary owned choice tail ih =>
      simp only [SelectedTree.freshClocks]
      have hLift := cons_lift (xs:=tail.freshClocks) (ordinary_input_support choice)
      have hp : Local.predicate choice.p∈owned.locals := by rw [choice.split]; simp
      constructor
      · apply owned.outside_clock_support _ Set.subset_union_left
        exact Set.union_subset ((owned.local_clock_support hp).trans (fun c hc => Or.inl (Or.inl hc))) (ih.1.trans hLift)
      · exact owned.outside_clock_support _ Set.subset_union_left (ih.2.trans hLift)
  | required owned choice tail ih =>
      simp only [SelectedTree.freshClocks]
      have hLift := Set.union_subset_union choice.input_clock_support
        (Set.Subset.rfl (s:={c | c∈tail.freshClocks}))
      exact ⟨owned.outside_clock_support _ Set.subset_union_left (ih.1.trans hLift),
        owned.outside_clock_support _ Set.subset_union_left (ih.2.trans hLift)⟩
  | optional owned choice upper forced tail ih =>
      simp only [SelectedTree.freshClocks]
      have hb := choice.input_clock_support
      have hu := (ordinary_input_support upper).trans
        (Set.union_subset_union hb (Set.Subset.rfl (s:={upper.x})))
      have hLift := cons_lift (xs:=tail.freshClocks) hu
      have hInput := hb.trans (Set.subset_union_left (t:={c | c∈upper.x::tail.freshClocks}))
      have hp : Local.predicate upper.p∈choice.child.locals := by rw [upper.split]; simp
      have hSource := (choice.child.local_clock_support hp).trans
        (Set.subset_union_left.trans hInput)
      constructor
      · apply owned.outside_clock_support _ Set.subset_union_left
        apply choice.child.outside_clock_support _ hInput
        exact Set.union_subset hSource (ih.1.trans hLift)
      · apply owned.outside_clock_support _ Set.subset_union_left
        exact choice.child.outside_clock_support _ hInput (ih.2.trans hLift)

end STLTableau.Section4.Finiteness
