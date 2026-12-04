import STLTableaux.Closure.Correctness.ClosureSoundness
import STLTableaux.Tableau.Stability.GeneratorStability
import STLTableaux.Closure.Residual.FreshNormalization

/-! Clock renaming and finite clock support for mixed transition forms. -/
namespace STLTableau.Section3
variable {Clock Var : Type*}

namespace Predicate

def rename (e : Equiv.Perm Clock) : Predicate Clock Var → Predicate Clock Var
  | .plain φ => .plain φ
  | .upper c b k I φ => .upper (e c) b k I φ
  | .bounded c d b q k I φ => .bounded (e c) (e d) b q k I φ

@[simp] theorem holds_rename (e : Equiv.Perm Clock) (p : Predicate Clock Var)
    (σ : FiniteSignal Var) (J : MarkedInterval) (α : ClockValuation Clock) :
    (p.rename e).holds σ J α ↔ p.holds σ J (α ∘ e) := by
  cases p with
  | plain => rfl
  | upper c b k I φ => cases I <;> cases k <;> rfl
  | bounded c d b q k I φ => cases I <;> cases k <;> rfl

@[simp] theorem invariant_rename (e : Equiv.Perm Clock) (p : Predicate Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) (hk : k.1 < P.size) :
    (p.rename e).Invariant σ P α k hk ↔ p.Invariant σ P (α ∘ e) k hk := by
  cases p with
  | plain => rfl
  | upper c b kind I φ => cases I <;> cases kind <;> rfl
  | bounded c d b q kind I φ => cases I <;> cases kind <;> rfl

@[simp] theorem formula_rename (e : Equiv.Perm Clock) (p : Predicate Clock Var) :
    (p.rename e).formula = p.formula := by
  cases p with
  | plain => rfl
  | upper c b kind I φ => cases kind <;> rfl
  | bounded c d b q kind I φ => cases kind <;> rfl

@[simp] theorem complexity_rename (p : Predicate Clock Var) (e : Equiv.Perm Clock) :
    (p.rename e).complexity = p.complexity := by cases p <;> rfl
end Predicate
namespace Local

def rename (e : Equiv.Perm Clock) : Local Clock Var → Local Clock Var
  | .terminal => .terminal
  | .marker m => .marker m
  | .predicate p => .predicate (p.rename e)

@[simp] theorem holds_rename (e : Equiv.Perm Clock) (l : Local Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    (l.rename e).holds σ P α k ↔ l.holds σ P (α ∘ e) k := by
  cases l with
  | terminal => rfl
  | marker => rfl
  | predicate p =>
      by_cases hk : k.1 < P.size
      · simpa only [rename, holds, toJudgement, Judgement.holds, dif_pos hk] using
          Predicate.holds_rename e p σ (P.interval ⟨k.1,hk⟩) α
      · simp [rename, holds, toJudgement, Judgement.holds, hk]

@[simp] theorem freeClocks_rename (e : Equiv.Perm Clock) (l : Local Clock Var) :
    (l.rename e).freeClocks = e '' l.freeClocks := by
  cases l with
  | terminal => simp [rename, freeClocks, toJudgement, Judgement.freeClocks]
  | marker => simp [rename, freeClocks, toJudgement, Judgement.freeClocks]
  | predicate p => cases p <;>
      simp [rename, Predicate.rename, freeClocks, toJudgement, Judgement.freeClocks,
        Set.image_insert_eq, Set.image_singleton]

theorem freeClocks_finite (l : Local Clock Var) : l.freeClocks.Finite := by
  cases l with
  | terminal => exact Set.finite_empty
  | marker => exact Set.finite_empty
  | predicate p => cases p <;> simp [freeClocks, toJudgement, Judgement.freeClocks]

end Local
namespace Guard

def rename (e : Equiv.Perm Clock) (g : Guard Clock) : Guard Clock := { g with clock := e g.clock }
@[simp] theorem holds_rename (e : Equiv.Perm Clock) (g : Guard Clock) (α : ClockValuation Clock) :
    (g.rename e).holds α ↔ g.holds (α ∘ e) := Iff.rfl

end Guard
namespace StateForm

def rename (e : Equiv.Perm Clock) (S : StateForm Clock Var) : StateForm Clock Var :=
  ⟨Guard.rename e '' S.guards, S.guards_finite.image _, S.resets.rename e,
    Local.rename e '' S.locals, S.locals_finite.image _⟩

theorem localClocks_finite (S : StateForm Clock Var) : S.localClocks.Finite := by
  have he : S.localClocks = ⋃ l ∈ S.locals, l.freeClocks := by ext c; simp [localClocks]
  rw [he]
  exact S.locals_finite.biUnion (fun l _ => l.freeClocks_finite)

theorem freeClocks_finite (S : StateForm Clock Var) : S.freeClocks.Finite := by
  apply Set.Finite.union
  · exact (S.guards_finite.image Guard.clock).subset (by rintro c ⟨g,hg,rfl⟩; exact ⟨g,hg,rfl⟩)
  · exact S.localClocks_finite.sdiff

@[simp] theorem localClocks_rename (S : StateForm Clock Var) (e : Equiv.Perm Clock) :
    (S.rename e).localClocks = e '' S.localClocks := by
  ext c
  simp only [localClocks, rename, Set.mem_setOf_eq, Set.mem_image, Local.freeClocks_rename]
  aesop

@[simp] theorem freeClocks_rename (S : StateForm Clock Var) (e : Equiv.Perm Clock) :
    (S.rename e).freeClocks = e '' S.freeClocks := by
  have hg : (S.rename e).guardClocks = e '' S.guardClocks := by
    ext c; simp [guardClocks, rename, Guard.rename, Set.mem_image]; aesop
  rw [freeClocks,hg,localClocks_rename]
  change _ ∪ (_ \ (S.resets.rename e).clocks) = _
  rw [ClockResetSet.clocks_rename, ← Set.image_sdiff e.injective, ← Set.image_union]
  rfl

theorem holds_rename (S : StateForm Clock Var) (e : Equiv.Perm Clock)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    (S.rename e).holds σ P α k ↔ S.holds σ P (α ∘ e) k := by
  simp only [rename, holds, Set.forall_mem_image, Guard.holds_rename, Local.holds_rename,
    ClockResetSet.apply_rename]

end StateForm
namespace TransitionForm

def boundClocks (Φ : TransitionForm Clock Var) : Set Clock :=
  Φ.current.resets.clocks ∪ match Φ.nextPart with | none => ∅ | some N => N.resets.clocks

def allClocks (Φ : TransitionForm Clock Var) : Set Clock := Φ.freeClocks ∪ Φ.boundClocks

theorem bodyFreeClocks_finite (Φ : TransitionForm Clock Var) : Φ.bodyFreeClocks.Finite := by
  apply Set.Finite.union Φ.current.localClocks_finite
  cases hn : Φ.nextPart with
  | none => exact Set.finite_empty
  | some N => exact N.freeClocks_finite

theorem freeClocks_finite (Φ : TransitionForm Clock Var) : Φ.freeClocks.Finite := by
  apply Set.Finite.union
  · exact (Φ.current.guards_finite.image Guard.clock).subset
      (by rintro c ⟨g,hg,rfl⟩; exact ⟨g,hg,rfl⟩)
  · exact Φ.bodyFreeClocks_finite.sdiff

theorem boundClocks_finite (Φ : TransitionForm Clock Var) : Φ.boundClocks.Finite := by
  apply Set.Finite.union Φ.current.resets.finite_domain
  cases hn : Φ.nextPart with
  | none => exact Set.finite_empty
  | some N => exact N.resets.finite_domain

theorem allClocks_finite (Φ : TransitionForm Clock Var) : Φ.allClocks.Finite :=
  Φ.freeClocks_finite.union Φ.boundClocks_finite

end TransitionForm
end STLTableau.Section3
