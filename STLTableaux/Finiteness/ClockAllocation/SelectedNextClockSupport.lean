import STLTableaux.Finiteness.Derivation.Selection.SelectedClockSupport
import STLTableaux.Finiteness.Derivation.NextResetProvenance

/-! Relates the clocks of a normalized next judgement to its syntactic next payloads. -/
namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

def normalizedNextClocks (F : Section3.TransitionForm Clock Var) : Set Clock :=
  match F.nextPart with
  | none => ∅
  | some N => (Section3.TransitionForm.ofState N).allClocks

private theorem state_union_clocks (N M : Section3.StateForm Clock Var) :
    (Section3.TransitionForm.ofState (N.union M)).allClocks =
      (Section3.TransitionForm.ofState N).allClocks ∪
      (Section3.TransitionForm.ofState M).allClocks :=
  NormalizationSupport.allClocks_union (.ofState N) (.ofState M)

private theorem next_union (F G : Section3.TransitionForm Clock Var) :
    normalizedNextClocks (F.union G) = normalizedNextClocks F ∪ normalizedNextClocks G := by
  cases hf : F.nextPart <;> cases hg : G.nextPart <;>
    simp [normalizedNextClocks,Section3.TransitionForm.union,
      Section3.TransitionForm.unionNext,hf,hg,state_union_clocks]

theorem SafeNormalization.nextClocks_eq_syntax
    {J : MixedJ Clock Var} {F : Section3.TransitionForm Clock Var}
    (h : SafeNormalization J F) : normalizedNextClocks F = nextSyntaxClocks J := by
  induction h with
  | terminal | clock | marker | predicate => rfl
  | conj h g hc ih ig => exact (next_union _ _).trans (congrArg₂ Set.union ih ig)
  | reset R h hd ih => exact ih
  | @next J F h hn ih =>
      change (Section3.TransitionForm.ofState _).allClocks = syntaxClocks _
      have he : Section3.TransitionForm.ofState F.current = F := by
        cases F with
        | mk current nextPart => cases nextPart <;> simp_all [Section3.TransitionForm.ofState]
      rw [he]
      exact h.allClocks_eq_syntax

theorem nextSyntaxClocks_payloads (J : MixedJ Clock Var) (c : Clock) :
    c∈nextSyntaxClocks J ↔ ∃K∈nextPayloads J,c∈syntaxClocks K := by
  induction J with
  | terminal | clock | marker | predicate => simp [nextSyntaxClocks,nextPayloads]
  | next K => simp [nextSyntaxClocks,nextPayloads]
  | reset R J ih => exact ih
  | conj J K ih ik =>
      simp only [nextSyntaxClocks,nextPayloads,Set.mem_union,ih,ik]
      aesop

end STLTableau.Section4.Finiteness
