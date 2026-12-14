/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.ClockAllocation.OrientedAllocation
import STLTableaux.Finiteness.Correctness.RawFiniteTableau

/-! The oriented graph restricts the simplified tableau. A common orientation
encodes the generator and transition form. Entry labels and the stored
generator refer to the same concrete names. No clock quotient is used. -/
namespace STLTableau.Section4.Orient
open Section3 Finiteness SharedSpare ResetTrimming
open scoped STL
local notation "S" => Section3.StateForm
local notation "Fml" => Section3.TransitionForm
noncomputable section
variable {Clock Var : Type*} [Infinite Clock] {root : Formula Var}

variable [DecidableEq Clock]

def decode (b : Bits root) (G : Fml Clock Var) (M : S Clock Var) : ClosureState Clock Var :=
  ⟨trim (renameTransition (rot b) G), trimState (M.rename (rot b))⟩

def Encoded (root : Formula Var) (s : ClosureState Clock Var) :=
  ∃ (b : Bits root) (G : Fml Clock Var) (M : S Clock Var),
    G ∈ finiteRootInventory root ∧ Section3.TransitionForm.ofState M ∈ finiteRootInventory root ∧
    s = decode b G M

/-- Check all actual right events, including ones erased by trimming.
The only degenerate certificate is the local-empty completion. -/
def Licensed (root : Formula Var) (s : ClosureState Clock Var) :=
  (s.generator.locals = ∅ ∧ s.form = Section3.TransitionForm.ofState s.generator) ∨
  ∃ (N : S Clock Var) (J H Er : MixedJ Clock Var) (W : Set Clock)
    (o : OwnedPending J N.resets W) (E : Set (Predicate Clock Var)) (U : Set Clock)
    (t : SelectedTree E U o H Er) (G : Fml Clock Var) (z : Equiv.Perm Clock),
    SafeNormalization J (.ofState N) ∧ SafeNormalization H G ∧
    SafeNormalization Er G.atomicProjection ∧
    Choices root t z ∧ Allocated root t z ∧ s.generator = trimState (N.rename z) ∧
    s.form = trim (renameTransition z G)

def Good (root : Formula Var) (s : ClosureState Clock Var) :=
  Encoded root s ∧ Licensed root s

abbrev Orig (X : Set Var) (root : Formula Var) :=
  RawFiniteness.simplifiedTableau X (↑(palette (Clock := Clock) root) : Set Clock) root

def base (X : Set Var) (root : Formula Var) :=
  Subgraph.restrict (Orig (Clock := Clock) X root) {s | Good root s}

/-- Require the very generator used on entry. -/
def graph (X : Set Var) (root : Formula Var) : Tableau Clock Var (ClosureState Clock Var) :=
  { base X root with
    edges := {e | e ∈ (base X root).edges ∧ e.1.form.nextPart = some e.2.2.generator}
    initial := {e | e ∈ (base X root).initial ∧ e.2.generator = plainInitialState root} }

theorem valid (X : Set Var) (root : Formula Var) (p : Path Clock (ClosureState Clock Var))
    (h : p.valid (base X root)) (l : RawPairedTableau.Linked p) : p.valid (graph X root) := by
  induction p with
  | last => exact h
  | step e s p ih => exact ⟨h.1, ih h.2.1 l.2.2, h.2.2, l.2.1⟩

theorem forget (X : Set Var) (root : Formula Var) (p : Path Clock (ClosureState Clock Var))
    (h : p.valid (graph X root)) : p.valid (base X root) := by
  induction p with
  | last => exact h
  | step e s p ih => exact ⟨h.1, ih h.2.1, h.2.2.1⟩

section
variable (X : Set Var) (root : Formula Var)
local notation "G" => graph (Clock := Clock) X root

theorem clocks_exact :
    Nat.card ↥(G).clocks = ∑ u ∈ rootTemporalSignatures root, (2 * intervalResolution u.2.1 + 1) :=
  RawFiniteness.finiteTableau_clocks_exact X root

theorem clocks_le : Nat.card ↥(G).clocks ≤
    literalFormulaSize root * (2 * formulaResolution root + 1) :=
  RawFiniteness.finiteTableau_clock_card_le_size X root
end

/- Count one transition form, one state form and at most one orientation
bit per virtual slot. This count does not assume a bound on derivation length. -/
theorem state_bound (X : Set Var) (root : Formula Var) :
    (graph (Clock := Clock) X root).states.Finite ∧
    Nat.card ↥(graph (Clock := Clock) X root).states ≤
      2 ^ (281 * literalFormulaSize root * formulaResolution root + 10) := by
  classical
  let t := table (Clock := Clock) root
  let l := FiniteInventory.locals (rootPlainFormulas root) t
  let g := FiniteInventory.guards t
  let r := FiniteInventory.resets t
  let A := ↥(finiteRootInventory (Clock := Clock) root)
  let Y := {n // FiniteInventory.Within l g r n}
  let V := ↥(graph (Clock := Clock) X root).states
  let U := Bits root × A × Y
  haveI : Finite A := Set.finite_coe_iff.mpr (FiniteInventory.sparse_transition_finite _ _)
  haveI : Finite Y := Finite.of_injective _ (FiniteInventory.encode_injective l g r)
  let dec (u : U) := decode u.1 u.2.1.val u.2.2.val
  have rep (s : V) : ∃ u : U, s.val = dec u := by
    obtain ⟨b, F, N, hF, hN, h⟩ := s.property.2.1
    exact ⟨(b, ⟨F, hF⟩, ⟨N, hN.1⟩), h⟩
  choose tag htag using rep
  have inj : Function.Injective tag := by
    intro s v hv
    exact Subtype.ext ((htag s).trans ((congrArg dec hv).trans (htag v).symm))
  have ha : Nat.card A ≤ 2 ^ (2*(l.card + g.card + r.card)+1) :=
    FiniteInventory.transition_card_le l g r
  have hy : Nat.card Y ≤ 2 ^ (l.card + g.card + r.card) := by
    rw [← FiniteInventory.code_card]
    exact Nat.card_le_card_of_injective _ (FiniteInventory.encode_injective l g r)
  have hb : Nat.card (Bits root) = 2 ^ Fintype.card (RootSlot root) := by
    simp [Bits, Nat.card_eq_fintype_card]
  have h1 : 2*(l.card + g.card + r.card)+1 ≤
      186 * literalFormulaSize root * formulaResolution root + 7 := exponent root
  have h2 := rootSlot_card_le_size_resolution root
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective _ inj), ?_⟩
  calc
    _ ≤ Nat.card U := Nat.card_le_card_of_injective _ inj
    _ = Nat.card (Bits root) * (Nat.card A * Nat.card Y) := by rw [Nat.card_prod, Nat.card_prod]
    _ ≤ 2 ^ Fintype.card (RootSlot root) *
        (2 ^ (2*(l.card + g.card + r.card)+1) * 2 ^ (l.card + g.card + r.card)) :=
      Nat.mul_le_mul hb.le (Nat.mul_le_mul ha hy)
    _ ≤ _ := by
      rw [←pow_add, ←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [mul_assoc] at h1 h2 ⊢
      omega

omit [Infinite Clock] [DecidableEq Clock] in
theorem supp_map (N : S Clock Var) (e : Equiv.Perm Clock) :
    stateClockSupport (N.rename e) = e '' stateClockSupport N := by
  unfold stateClockSupport
  rw [guardClocks_rename, Section3.StateForm.localClocks_rename, Set.image_union, Set.image_union]
  congr 1
  ext x
  change (∃ a, N.resets.value (e.symm x) = some a) ↔ _
  rw [Equiv.image_eq_preimage_symm]
  rfl

omit [Infinite Clock] [DecidableEq Clock] in
theorem trim_supp (G : Fml Clock Var) : (trim G).allClocks ⊆ G.allClocks := by
  rw [transition_support_eq, transition_support_eq]
  apply Set.union_subset_union
  · refine Set.union_subset_union (Set.Subset.rfl) ?_
    rw [show (trim G).current.resets =
      LocalResetSupport.restrictResets G.current.resets G.bodyFreeClocks from rfl,
      LocalResetSupport.restrictResets_clocks]
    exact Set.inter_subset_left
  · rw [trim_next]
    cases G.nextPart with
    | none => exact Set.Subset.rfl
    | some M =>
      change stateClockSupport (trimState M) ⊆ stateClockSupport M
      refine Set.union_subset_union (Set.Subset.rfl) ?_
      change (LocalResetSupport.restrictResets M.resets M.localClocks).clocks ⊆ _
      rw [LocalResetSupport.restrictResets_clocks]
      exact Set.inter_subset_left

omit [Infinite Clock] [DecidableEq Clock] in
theorem trans_supp (G : Fml Clock Var) (e : Equiv.Perm Clock) :
    (renameTransition e G).allClocks = e '' G.allClocks := by
  rw [transition_support_eq, transition_support_eq]
  cases h : G.nextPart <;> simp [renameTransition, h, supp_map, Set.image_union]

theorem actual_support (X : Set Var) (root : Formula Var) {s : ClosureState Clock Var}
    (hs : s ∈ (graph X root).states) :
    s.form.allClocks ⊆ (graph X root).clocks ∧
    (Section3.TransitionForm.ofState s.generator).allClocks ⊆ (graph X root).clocks := by
  obtain ⟨b, F, N, hF, hN, rfl⟩ := hs.2.1
  constructor
  · apply (trim_supp _).trans
    rw [trans_supp]
    rintro _ ⟨x, hx, rfl⟩
    exact rot_closed b (FiniteInventory.transition_allClocks_subset _ _ hF hx)
  · change (Section3.TransitionForm.ofState (trimState (N.rename (rot b)))).allClocks ⊆ _
    rw [complete_support, support_image]
    rintro _ ⟨x, hx, rfl⟩
    exact rot_closed b (FiniteInventory.transition_allClocks_subset _ _ hN (sub N hx))

omit [DecidableEq Clock] in
theorem in_catalog {s : RootSlot root} (h : reg s) {x : Clock} (b : Bits root)
    (hx : Pool s x) : (rot b (L s), rot b x) ∈ catalog s.1 := by
  classical
  rw [lrot _ h]
  let i : Fin (res s.1) := ⟨s.2.val, h⟩
  rcases partners b h hx with h1|h2
  · exact Finset.mem_image.mpr ⟨(i, b s, false), Finset.mem_univ _, Prod.ext rfl h1.symm⟩
  · exact Finset.mem_image.mpr ⟨(i, b s, true), Finset.mem_univ _, Prod.ext rfl h2.symm⟩

omit [DecidableEq Clock] in
theorem partner_short (s : RootSlot root) (i : Bool) :
    Pool (short s) (D (Clock := Clock) (if i then other s else s)) := by
  classical
  by_cases h : reg s
  · rw [fix_left h]; cases i <;> [exact .inl rfl; exact .inr rfl]
  unfold reg at h
  have hi : res s.1 ≤ s.2.val := Nat.le_of_not_gt h
  have hl : s.2.val = res s.1 := by
    have hu : s.2.val < res s.1 + 1 := s.2.isLt
    omega
  cases i
  · right
    change D (Clock := Clock) s = D (other (short s))
    have eq : s = other (short s) := by
      have ok := safe_short s
      unfold reg at ok
      unfold other
      rw [if_pos ok]
      unfold short
      rw [if_pos hi]
      have hj : s.2 = Fin.last _ := Fin.ext hl
      exact congrArg (fun p => (⟨s.1, p⟩ : RootSlot root)) hj
    exact congrArg D eq
  · left
    change D (Clock := Clock) (other s) = D (short s)
    simp only [other, short, if_neg h, if_pos hi]

def Covered (root : Formula Var) (N : S Clock Var) :=
  ∀ c d m n k I φ, Local.predicate (.bounded c d m n k I φ) ∈ N.locals →
    ∃ u : Sig root, (c, d) ∈ catalog u

omit [DecidableEq Clock] in
theorem unpack_pair {x y : Clock} (h : (x, y) ∈ SharedSpare.pairs root) :
    ∃ (s : RootSlot root) (i : Bool), (L (short s), D (if i then other s else s)) = (x, y) := by
  classical
  obtain ⟨⟨s, i⟩, _, he⟩ := Finset.mem_image.mp h
  exact ⟨s, i, he⟩

omit [DecidableEq Clock] in
theorem covered_rot (b : Bits root) (N : S Clock Var) (h : Paired root N) :
    Covered root (N.rename (rot b)) := by
  classical
  rintro c d m n k I φ ⟨l, hl, eq⟩
  cases l with
  | terminal | marker => cases eq
  | predicate p =>
    cases p with
    | plain | upper => cases eq
    | bounded x y m n k I φ =>
      cases eq
      obtain ⟨s, i, he⟩ := unpack_pair (h x y m n k I φ hl)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨_, in_catalog (safe_short s) b (partner_short s i)⟩

theorem all_pairs (X : Set Var) (root : Formula Var) {s : ClosureState Clock Var}
    (hs : s ∈ (graph X root).states) :
    Covered root s.generator ∧ Covered root s.form.current ∧
      ∀ M, s.form.nextPart = some M → Covered root M := by
  obtain ⟨b, F, N, hF, hN, rfl⟩ := hs.2.1
  refine ⟨covered_rot b N (paired_of_within root hN.1),
    covered_rot b F.current (paired_of_within root hF.1), ?_⟩
  intro M hn
  change (F.nextPart.map (Section3.StateForm.rename (rot b))).map trimState = some M at hn
  cases he : F.nextPart with
  | none => simp [he] at hn
  | some Y =>
    simp only [he, Option.map_some, Option.some.injEq] at hn
    subst M
    exact covered_rot b Y (paired_of_within root (hF.2 Y he))

end
end STLTableau.Section4.Orient
