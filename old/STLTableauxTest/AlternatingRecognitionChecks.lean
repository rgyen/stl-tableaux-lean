/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Correctness.RawFiniteTableau

/-! Compare the actual table of 6894628 with the uniform 2r+1 construction.
Every new run is an old run with the same states, guards and resets. -/
namespace STLTableau.Section4.Finiteness.AlternatingGraph
open SharedSpare FiniteInventory
noncomputable section
variable {Clock Var : Type*} [Infinite Clock] {root : Formula Var}

def previous (root : Formula Var) (s : RootSlot root) : Triple Clock Var :=
  ⟨L s, D s, D (other s), s.1.val.1, s.1.val.2.1, s.1.val.2.2⟩

def inventory (root : Formula Var) (F : Section3.TransitionForm Clock Var) :=
  TransitionWithin (locals (rootPlainFormulas root) (previous root))
    (guards (previous root)) (resets (previous root)) F

def vertices (root : Formula Var) : Set (ClosureState Clock Var) :=
  {s | inventory root s.form ∧ inventory root (.ofState s.generator)}

private theorem local_old (s : RootSlot root) (t : LocalTag) :
    ∃ u : RootSlot root, ∃ b : LocalTag,
      slotLocal (previous (Clock := Clock) root u) b = slotLocal (table root s) t := by
  by_cases h : reg s
  · exact ⟨s,t,by simp only [table,fix_left h,previous,L,D]⟩
  rcases s with ⟨u,i⟩
  have hi : i = Fin.last _ := Fin.ext (by
    change ¬i.val < temporalOriginCap u.val.2.1 at h
    rw [Fin.val_last]; omega)
  subst i
  have hp : 0 < res u := interval_resolution_pos _
  refine ⟨⟨u,0⟩,?_⟩
  rcases t with b | ⟨b,m,q⟩
  · exact ⟨.inl b,by simp [table,previous,slotLocal,short,L,res]⟩
  refine ⟨.inr (!b,m,q),?_⟩
  cases b <;> simp [table,previous,slotLocal,short,L,D,other,show res u =
    temporalOriginCap u.val.2.1 from rfl,show 0 < temporalOriginCap u.val.2.1 from hp]

private theorem old_clock (s : RootSlot root) (i : Fin 3) :
    ∃ u : RootSlot root, clockAt (previous (Clock := Clock) root u) i = clockAt (table root s) i ∧
      u.1 = s.1 := by
  fin_cases i
  · exact ⟨short s,rfl,by unfold short; split <;> rfl⟩
  · exact ⟨s,rfl,rfl⟩
  · exact ⟨s,rfl,rfl⟩

private theorem within_old {S : Section3.StateForm Clock Var}
    (h : Within (locals (rootPlainFormulas root) (table root))
      (guards (table root)) (resets (table root)) S) :
    Within (locals (rootPlainFormulas root) (previous root))
      (guards (previous root)) (resets (previous root)) S := by
  classical
  refine ⟨fun l hl => ?_,fun g hg => ?_,fun c a ha => ?_⟩
  · rcases Finset.mem_union.mp (h.1 hl) with hp|hp
    · exact Finset.mem_union_left _ hp
    obtain ⟨⟨s,t⟩,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨u,b,he⟩ := local_old (Clock := Clock) s t
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u,b),Finset.mem_univ _,he⟩)
  · obtain ⟨⟨s,i,k,j⟩,_,rfl⟩ := Finset.mem_image.mp (h.2.1 hg)
    obtain ⟨u,he,hu⟩ := old_clock (Clock := Clock) s i
    apply Finset.mem_image.mpr
    refine ⟨(u,i,k,j),Finset.mem_univ _,?_⟩
    dsimp only
    rw [he,show (previous (Clock := Clock) root u).interval =
        (table (Clock := Clock) root s).interval
      from congrArg (fun v : Sig root => v.val.2.1) hu]
  · obtain ⟨⟨s,i,j⟩,_,hx⟩ := Finset.mem_image.mp (h.2.2 c a ha)
    obtain ⟨u,he,hu⟩ := old_clock (Clock := Clock) s i
    apply Finset.mem_image.mpr
    refine ⟨(u,i,j),Finset.mem_univ _,?_⟩
    dsimp only
    rw [he,show (previous (Clock := Clock) root u).interval =
        (table (Clock := Clock) root s).interval
      from congrArg (fun v : Sig root => v.val.2.1) hu]
    exact hx

private theorem included : finitePairInventory (Clock := Clock) root ⊆ vertices root := by
  have h : ∀ F : Section3.TransitionForm Clock Var,
      F ∈ finiteRootInventory root → inventory root F :=
    fun _ hf => ⟨within_old hf.1,fun N hn => within_old (hf.2 N hn)⟩
  exact fun _ hs => ⟨h _ hs.1,h _ hs.2⟩

variable [DecidableEq Clock]
def graph (X : Set Var) (root : Formula Var) : Tableau Clock Var (ClosureState Clock Var) :=
  Subgraph.restrict (RawFiniteness.simplifiedTableau X
    (clocks (previous root) : Finset Clock) root) (vertices root)

omit [DecidableEq Clock] in
private theorem old_palette (root : Formula Var) :
    (clocks (previous (Clock := Clock) root)).card = Fintype.card (Name root) := by
  classical
  have eq : clocks (previous (Clock := Clock) root) = Finset.univ.image (code root) := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨s,i⟩,_,rfl⟩ := Finset.mem_image.mp hx
      apply Finset.mem_image.mpr
      fin_cases i
      · exact ⟨(s,false),Finset.mem_univ _,rfl⟩
      · exact ⟨(s,true),Finset.mem_univ _,rfl⟩
      · exact ⟨(other s,true),Finset.mem_univ _,rfl⟩
    · intro hx
      obtain ⟨⟨s,b⟩,_,rfl⟩ := Finset.mem_image.mp hx
      cases b
      · exact clockAt_mem (previous root) s 0
      · exact clockAt_mem (previous root) s 1
  rw [eq,Finset.card_image_of_injective _ (code root).injective,Finset.card_univ]

theorem saved_names (X : Set Var) (root : Formula Var) :
    Nat.card ↥(graph (Clock := Clock) X root).clocks =
      Nat.card ↥(RawFiniteness.finiteTableau (Clock := Clock) X root).clocks +
        (rootTemporalSignatures root).card := by
  change Nat.card ↥(clocks (previous (Clock := Clock) root)) =
    Nat.card ↥(palette (Clock := Clock) root) + _
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe,old_palette,palette_exact]

private theorem old_valid (X : Set Var) (root : Formula Var)
    (p : Path Clock (ClosureState Clock Var))
    (v : p.valid (RawFiniteness.simplifiedTableau X (finiteRootClocks root : Finset Clock) root)) :
    p.valid (RawFiniteness.simplifiedTableau X (clocks (previous root) : Finset Clock) root) := by
  induction p with
  | last => exact v
  | step e s t ih => exact ⟨v.1,ih v.2.1,v.2.2⟩

omit [DecidableEq Clock] in
private theorem old_vertices (p : Path Clock (ClosureState Clock Var))
    (hp : Subgraph.AllStates (finitePairInventory root) p) :
    Subgraph.AllStates (vertices root) p := by
  induction p with
  | last => exact included hp
  | step e s t ih => exact ⟨included hp.1,ih hp.2⟩

theorem same_recognition (X : Set Var) (root : Formula Var) (ready : root.MixedReady)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (stable : σ.StablePartition root P) :
    (RawFiniteness.finiteTableau (Clock := Clock) X root).recognizes Generated.labels_finite σ P ↔
      (graph (Clock := Clock) X root).recognizes Generated.labels_finite σ P := by
  constructor
  · rintro ⟨p,hr,ha,ht⟩
    obtain ⟨hr,hp⟩ := (Subgraph.run_iff _ _ p).mp hr
    have ha := ((Subgraph.accepting_iff _ _ p).mp ha).1
    have valid := old_valid X root p hr.1
    have all := old_vertices (root := root) p hp
    exact ⟨p,(Subgraph.run_iff _ _ p).mpr ⟨⟨valid,hr.2⟩,all⟩,
      (Subgraph.accepting_iff _ _ p).mpr ⟨⟨valid,ha.2⟩,all⟩,ht⟩
  intro h
  exact RawFiniteness.finiteTableau_complete X root ready σ P stable
    (RawFiniteness.simplifiedTableau_sound X _ root σ P (Subgraph.recognizes_lift _ _ _ σ P h))

#print axioms saved_names
#print axioms same_recognition
end
end STLTableau.Section4.Finiteness.AlternatingGraph
