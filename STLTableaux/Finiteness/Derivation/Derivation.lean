import STLTableaux.Finiteness.Derivation.BoundaryExtension
import STLTableaux.Closure.Correctness.MixedConcreteClosure
import STLTableaux.Rules.Unbounded.UnboundedCorrectness
import STLTableaux.Semantics.Invariants.NumericInvariant

/-! Finite derivations for resolving judgements in context. The constructors
record syntactic steps. The invariant obligations of their occurrences are
stated separately. -/
namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}
abbrev MixedJ := Section3.Judgement

/-- A branch of one of the concrete expansion rules, before normalization. -/
inductive RawBranch [DecidableEq Clock] : Predicate Clock Var → MixedJ Clock Var → Prop
  | finite {p : IntervalPredicate Clock Var} {R : ExpansionRule Clock Var}
      (rule : STLTableau.ConcreteRule p R) {B : STLTableau.Judgement Clock Var}
      (member : B ∈ R.branches) : RawBranch (Predicate.ofFinite p) (Judgement.ofFinite B)
  | infinite {p : UnboundedClocked.Predicate Clock Var}
      {Bs : List (UnboundedClocked.Node Clock Var)} (rule : UnboundedClocked.ConcreteRule p Bs)
      {B : UnboundedClocked.Node Clock Var} (member : B ∈ Bs) :
      RawBranch (Predicate.ofUnbounded p) (Judgement.ofUnbounded B)
  | opening (c : Clock) (m : Marker) (kind : TemporalKind) (a : NNReal) (φ : Formula Var) :
      RawBranch (.plain (UnboundedClocked.formula kind a φ))
        (Judgement.ofUnbounded (UnboundedClocked.opening c m kind a φ))

/-- All names, including reset bindings and next guards, for syntactic freshness. -/
def syntaxClocks : MixedJ Clock Var → Set Clock
  | .terminal | .marker _ | .predicate (.plain _) => ∅
  | .clock c _ _ | .predicate (.upper c _ _ _ _) => {c}
  | .predicate (.bounded c d _ _ _ _ _) => {c,d}
  | .conj J K => syntaxClocks J ∪ syntaxClocks K
  | .next J => syntaxClocks J
  | .reset R J => R.clocks ∪ syntaxClocks J

def resetNames : MixedJ Clock Var → Set Clock
  | .reset R J => R.clocks ∪ resetNames J
  | .conj J K => resetNames J ∪ resetNames K
  | .next J => resetNames J
  | _ => ∅

/-- Newly bound names must be fresh against every name in the pending context.
Resets of a source predicate's own clocks are not new introductions. -/
def FreshFor (p : Predicate Clock Var) (B Γ : MixedJ Clock Var) : Prop :=
  Disjoint (resetNames B \ syntaxClocks (.predicate p))
    (syntaxClocks Γ ∪ syntaxClocks (.predicate p))

/-- The same whole-syntax freshness test with an explicitly absent context.
No dummy truth judgement or extra clock represents the empty context. -/
def FreshWithoutContext (p : Predicate Clock Var) (B : MixedJ Clock Var) : Prop :=
  Disjoint (resetNames B \ syntaxClocks (.predicate p)) (syntaxClocks (.predicate p))

/-- Whole-body disjointness makes the reset act identically on free names. -/
theorem reset_apply_agrees_on_free (R : ClockResetSet Clock) (J : MixedJ Clock Var)
    (hd : Disjoint R.clocks J.freeClocks) (α : ClockValuation Clock) :
    ∀ c ∈ J.freeClocks, R.apply α c = α c := by
  intro c hc
  cases hr : R.value c with
  | none => simp only [ClockResetSet.apply,hr]
  | some v => exact False.elim (Set.disjoint_left.1 hd ⟨v,hr⟩ hc)

/-- Least syntactic congruence for associativity, commutativity, and
idempotence of conjunction and the scoped reset laws. `StructuralEq` is an
alias for this relation. -/
inductive ACIdem : MixedJ Clock Var → MixedJ Clock Var → Prop
  | refl (J) : ACIdem J J
  | symm {J K} : ACIdem J K → ACIdem K J
  | trans {J K L} : ACIdem J K → ACIdem K L → ACIdem J L
  | assoc (J K L) : ACIdem (.conj (.conj J K) L) (.conj J (.conj K L))
  | comm (J K) : ACIdem (.conj J K) (.conj K J)
  | idem (J) : ACIdem (.conj J J) J
  | conj {J J' K K'} : ACIdem J J' → ACIdem K K' → ACIdem (.conj J K) (.conj J' K')
  | reset (R) {J K} : ACIdem J K → ACIdem (.reset R J) (.reset R K)
  | resetDistrib (R) (J K) :
      ACIdem (.reset R (.conj J K)) (.conj (.reset R J) (.reset R K))
  | resetUnused (R) (J) : Disjoint R.clocks J.freeClocks → ACIdem (.reset R J) J
  | resetNested (R S) (J) : ACIdem (.reset R (.reset S J)) (.reset (S.union R) J)

abbrev StructuralEq := @ACIdem

theorem ACIdem.holds_iff {J K : MixedJ Clock Var} (h : ACIdem J K)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) :
    Judgement.holds σ P α k J ↔ Judgement.holds σ P α k K := by
  induction h generalizing α with
  | refl => rfl
  | symm h ih => exact (ih α).symm
  | trans h g ih ig => exact (ih α).trans (ig α)
  | assoc => exact and_assoc
  | comm => exact and_comm
  | idem => exact and_self_iff
  | conj h g ih ig => exact and_congr (ih α) (ig α)
  | reset R h ih => exact ih (R.apply α)
  | resetDistrib R J K => rfl
  | resetUnused R J hd =>
      exact Judgement.holds_congr_of_agree (reset_apply_agrees_on_free R J hd α) σ P k
  | resetNested R S J =>
      simp only [Judgement.holds,ClockResetSet.apply_union_eq_comp]

/-- Under actual consistency, the left-biased reset maps agree in either order. -/
theorem reset_union_comm_of_consistent (R S : ClockResetSet Clock) (h : R.Consistent S) :
    R.union S = S.union R := by
  have hext : ∀ T U : ClockResetSet Clock, T.value = U.value → T = U := by
    intro T U hvalue
    cases T
    cases U
    cases hvalue
    rfl
  apply hext
  funext c
  simp only [ClockResetSet.union]
  cases hr : R.value c with
  | none => cases hs : S.value c <;> rfl
  | some v =>
      cases hs : S.value c with
      | none => rfl
      | some w =>
          have he : v = w := h c v w hr hs
          cases he
          rfl

/-- Conjunct occurrence never crosses a next or reset boundary. -/
inductive Conjunct : MixedJ Clock Var → MixedJ Clock Var → Prop
  | here (J) : Conjunct J J
  | left {J K L} : Conjunct J L → Conjunct (.conj J K) L
  | right {J K L} : Conjunct K L → Conjunct (.conj J K) L

/-- The exact reset value used by a temporal check branch. -/
def lowerEndpoint : TimeInterval → NNReal
  | .bounded I => ⟨I.lower,I.lower_nonnegative⟩
  | .unbounded a => a

/-- Frozen successors of actual defer or check schemas. Check resets use
precisely the interval lower endpoint and retain the current marker. -/
inductive FrozenOccurrence [DecidableEq Clock] : MixedJ Clock Var → Clock → Clock →
    Marker → Marker → TemporalKind → TimeInterval → Formula Var → Prop
  | defer {N c d m ℓ kind I φ} :
      Conjunct N (.reset (ClockResetSet.singleton d 0)
        (.conj (.predicate (.bounded c d m (¬ₘ ℓ) kind I φ)) (.marker ℓ))) →
      FrozenOccurrence N c d m ℓ kind I φ
  | check {N c d ℓ kind I φ} :
      Conjunct N (.reset ((ClockResetSet.singleton c (lowerEndpoint I)).union
        (ClockResetSet.singleton d 0))
        (.conj (.predicate (.bounded c d ℓ (¬ₘ ℓ) kind I φ)) (.marker ℓ))) →
      FrozenOccurrence N c d ℓ ℓ kind I φ

/-- A branch for the `↑` form with its next judgement and the reset and
marker occurrence in that judgement. -/
structure FrozenByUpper [DecidableEq Clock] (c d : Clock) (m ℓ : Marker)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) where
  distinct : c ≠ d
  sourceMarker : Marker
  branch : MixedJ Clock Var
  nextBody : MixedJ Clock Var
  actual : RawBranch (.upper c sourceMarker kind I φ) branch
  nextOccurrence : Conjunct branch (.next nextBody)
  frozenOccurrence : FrozenOccurrence nextBody c d m ℓ kind I φ

/-- Only atomic current requirements or a literal next requirement may stop. -/
inductive ResolutionLeaf : MixedJ Clock Var → Prop
  | terminal : ResolutionLeaf .terminal
  | clock (c r a) : ResolutionLeaf (.clock c r a)
  | marker (m) : ResolutionLeaf (.marker m)
  | atomic (p) : p.IsAtomic → ResolutionLeaf (.predicate p)
  | next (N) : ResolutionLeaf (.next N)

/-- Add only the strict zero comparison; the closed case is automatic for
nonnegative clock values and needs no guard or new truth syntax. -/
def withBoundaryGuard (c : Clock) (b : Marker) (Γ : MixedJ Clock Var) : MixedJ Clock Var :=
  match b with
  | .closed => Γ
  | .open => .conj (.clock c .gt 0) Γ

theorem withBoundaryGuard_holds (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (c : Clock) (b : Marker) (Γ : MixedJ Clock Var) :
    Judgement.holds σ P α k (withBoundaryGuard c b Γ) ↔
      (0 : ℝ) <[b] (α c : ℝ) ∧ Judgement.holds σ P α k Γ := by
  cases b with
  | «open» => simp [withBoundaryGuard, Judgement.holds, ClockRelation.Holds]
  | closed =>
      simp only [withBoundaryGuard, markedLT_closed]
      exact (and_iff_right (α c).coe_nonneg).symm

/-- A finite declarative proof tree. The last two indices are the full output
and its atomic/next leaves. Expansion retains its source only after the child
resolves the selected branch together with the entire other pending context.
There is deliberately no reflexive non-atomic leaf. -/
inductive Resolve [DecidableEq Clock] :
    MixedJ Clock Var → MixedJ Clock Var → MixedJ Clock Var → Type _
  | leaf {J} : ResolutionLeaf J → Resolve J J J
  | conj {J K H G A B} : Resolve J H A → Resolve K G B →
      Resolve (.conj J K) (.conj H G) (.conj A B)
  | reset (R) {J H A} : Resolve J H A → Resolve (.reset R J) (.reset R H) (.reset R A)
  | structural {J K H A} : ACIdem J K → Resolve K H A → Resolve J H A
  | expandCtx {p B Γ H A} : RawBranch p B → (¬ p.IsAtomic) → FreshFor p B Γ →
      Resolve (.conj B Γ) H A → Resolve (.conj (.predicate p) Γ) (.conj (.predicate p) H) A
  | expandSolo {p B H A} : RawBranch p B → (¬ p.IsAtomic) → FreshWithoutContext p B →
      Resolve B H A → Resolve (.predicate p) (.conj (.predicate p) H) A
  | boundaryRequired {c d m ℓ kind I φ Γ H A} : FrozenByUpper c d m ℓ kind I φ →
      (d ∉ Γ.freeClocks) →
      Resolve (.conj (.predicate (.upper c m kind I φ))
        (.conj (.marker ℓ) (withBoundaryGuard c (Marker.imp ℓ m) Γ))) H A →
      Resolve (.reset (ClockResetSet.singleton d 0)
        (.conj (.conj (.predicate (.bounded c d m (¬ₘ ℓ) kind I φ))
          (.predicate (.plain (timedFormula kind I φ)))) (.conj (.marker ℓ) Γ))) H A
  | boundaryOptional {c d m ℓ kind I φ Γ H A} : FrozenByUpper c d m ℓ kind I φ →
      (d ∉ Γ.freeClocks) →
      Resolve (.conj (.predicate (.upper c m kind I φ))
        (.conj (.marker ℓ) (withBoundaryGuard c (Marker.imp ℓ m) Γ))) H A →
      Resolve (.reset (ClockResetSet.singleton d 0)
        (.conj (.predicate (.bounded c d m (¬ₘ ℓ) kind I φ)) (.conj (.marker ℓ) Γ))) H A
  | unusedReset {J H A} (d : Clock) (v : NNReal) : (d ∉ J.freeClocks) →
      (d ∉ H.freeClocks) → Resolve J H A → Resolve (.reset (ClockResetSet.singleton d v) J) H A

theorem recover_boundary_input [DecidableEq Clock]
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (c d : Clock) (m ℓ : Marker) (kind : TemporalKind) (I : TimeInterval)
    (φ : Formula Var) (Γ : MixedJ Clock Var) (hcd : c ≠ d) (hdΓ : d ∉ Γ.freeClocks)
    (hc : (0 : ℝ) <[Marker.imp ℓ m] (α c : ℝ))
    (hs : Judgement.holds σ P α k
      (.conj (.predicate (.upper c m kind I φ)) (.conj (.marker ℓ) Γ))) :
    Judgement.holds σ P α k (.reset (ClockResetSet.singleton d 0)
      (.conj (.conj (.predicate (.bounded c d m (¬ₘ ℓ) kind I φ))
        (.predicate (.plain (timedFormula kind I φ)))) (.conj (.marker ℓ) Γ))) := by
  have hm : ∀ hk : k.1 < P.size, ℓ = (P.interval ⟨k.1,hk⟩).leftBoundary := by
    intro hk
    exact (show (P.interval ⟨k.1,hk⟩).leftBoundary = ℓ from
      by simpa only [Judgement.holds, dif_pos hk] using hs.2.1).symm
  have he := boundary_merge_remove_right_reset σ P α k ClockResetSet.empty
    c d m ℓ kind I φ (.conj (.marker ℓ) Γ) hcd
    (by simpa only [Section3.Judgement.freeClocks, Set.mem_union,
      Set.mem_empty_iff_false, false_or] using hdΓ) hm hc
  have he' : Judgement.holds σ P α k (.reset (ClockResetSet.singleton d 0)
      (.conj (.conj (.predicate (.bounded c d m (¬ₘ ℓ) kind I φ))
        (.predicate (.plain (timedFormula kind I φ)))) (.conj (.marker ℓ) Γ))) ↔
      Judgement.holds σ P α k
        (.conj (.predicate (.upper c m kind I φ)) (.conj (.marker ℓ) Γ)) := by
    simpa only [Judgement.holds, ClockResetSet.apply_empty] using he
  exact he'.2 hs

/-- Raw non-predicate truth depends only on syntactically free clocks,
including guards below next. Predicate truth is never used in this lemma. -/
theorem nonPredicate_congr_of_agree {J : MixedJ Clock Var} {α β : ClockValuation Clock}
    (h : ∀ c ∈ J.freeClocks, α c = β c) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (k : STLTableau.Judgement.Position P) :
    Judgement.nonPredicateHolds σ P α k J ↔ Judgement.nonPredicateHolds σ P β k J := by
  induction J generalizing α β k with
  | terminal => rfl
  | marker => rfl
  | predicate => rfl
  | clock c r a =>
      have hc := h c (by simp [Section3.Judgement.freeClocks])
      simp only [Judgement.nonPredicateHolds,hc]
  | conj J K ih ig =>
      exact and_congr (ih (fun c hc => h c (Or.inl hc)) k)
        (ig (fun c hc => h c (Or.inr hc)) k)
  | next J ih =>
      simp only [Judgement.nonPredicateHolds]
      split
      · apply ih
        intro c hc
        simp only [ClockResetSet.elapse,h c hc]
      · rfl
  | reset R J ih =>
      apply ih
      intro c hc
      cases hr : R.value c with
      | some v => simp [ClockResetSet.apply,hr]
      | none =>
          have hnot : c ∉ R.clocks := by
            rintro ⟨v,hv⟩
            rw [hr] at hv
            cases hv
          simpa only [ClockResetSet.apply,hr] using h c ⟨hc,hnot⟩

theorem nonPredicate_unused_singleton_reset [DecidableEq Clock]
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (d : Clock) (v : NNReal) (J : MixedJ Clock Var) (hd : d ∉ J.freeClocks) :
    Judgement.nonPredicateHolds σ P α k (.reset (ClockResetSet.singleton d v) J) ↔
    Judgement.nonPredicateHolds σ P α k J := by
  change Judgement.nonPredicateHolds σ P ((ClockResetSet.singleton d v).apply α) k J ↔ _
  apply nonPredicate_congr_of_agree
  intro c hc
  exact ClockResetSet.apply_singleton_of_ne v α (by
    intro h
    subst c
    exact hd hc)

theorem ACIdem.nonPredicate_iff {J K : MixedJ Clock Var} (h : ACIdem J K)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) :
    Judgement.nonPredicateHolds σ P α k J ↔ Judgement.nonPredicateHolds σ P α k K := by
  induction h generalizing α with
  | refl => rfl
  | symm h ih => exact (ih α).symm
  | trans h g ih ig => exact (ih α).trans (ig α)
  | assoc => exact and_assoc
  | comm => exact and_comm
  | idem => exact and_self_iff
  | conj h g ih ig => exact and_congr (ih α) (ig α)
  | reset R h ih => exact ih (R.apply α)
  | resetDistrib R J K => rfl
  | resetUnused R J hd =>
      exact nonPredicate_congr_of_agree (reset_apply_agrees_on_free R J hd α) σ P k
  | resetNested R S J =>
      simp only [Judgement.nonPredicateHolds,ClockResetSet.apply_union_eq_comp]

theorem withBoundaryGuard_nonPredicate (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) (c : Clock) (b : Marker) (Γ : MixedJ Clock Var) :
    Judgement.nonPredicateHolds σ P α k (withBoundaryGuard c b Γ) ↔
      (0 : ℝ) <[b] (α c : ℝ) ∧ Judgement.nonPredicateHolds σ P α k Γ := by
  cases b with
  | «open» => simp [withBoundaryGuard,Judgement.nonPredicateHolds,ClockRelation.Holds]
  | closed =>
      simp only [withBoundaryGuard,markedLT_closed]
      exact (and_iff_right (α c).coe_nonneg).symm

end STLTableau.Section4.Finiteness
