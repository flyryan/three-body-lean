import SampleRootFinal

/-! Encode a logical condition as the vanishing of a total algebraic measurement. -/
namespace Three.SampleTerm
noncomputable section
open MvPolynomial Filter Topology Set SampleSwap SampleLimit SampleTerm
variable {ι κ : Type} {f g : Signal ι}


abbrev Test (ι : Type) := ℝ → ℝ → (ι → ℝ) → Prop

def Rule (P : Test ι) : Prop :=
  ∃ f, Term f ∧ ∀ s t x, f s t x = 0 ↔ P s t x

namespace Rule
variable {P Q : Test ι}

lemma congr (a : Rule P) (b : ∀ s t x, P s t x ↔ Q s t x) : Rule Q := by
  obtain ⟨f,h,r⟩ := a
  exact ⟨f,h,fun s t x => (r s t x).trans (b s t x)⟩

lemma fixed (p : Prop) : Rule (ι:=ι) (fun _ _ _ => p) := by
  by_cases h : p
  · exact ⟨_,Term.const 0,fun _ _ _ => iff_of_true rfl h⟩
  exact ⟨_,Term.const 1,fun _ _ _ => iff_of_false one_ne_zero h⟩

theorem both (a : Rule P) (b : Rule Q) :
    Rule (fun s t x => P s t x ∧ Q s t x) := by
  obtain ⟨f,h,r⟩ := a
  obtain ⟨g,k,q⟩ := b
  refine ⟨_,(h.pow 2).add (k.pow 2),fun s t x => ?_⟩
  rw [sqs,r,q]

theorem either (a : Rule P) (b : Rule Q) :
    Rule (fun s t x => P s t x ∨ Q s t x) := by
  obtain ⟨f,h,r⟩ := a
  obtain ⟨g,k,q⟩ := b
  refine ⟨_,h.mul k,fun s t x => ?_⟩
  rw [mul_eq_zero,r,q]

theorem deny (a : Rule P) : Rule (fun s t x => ¬ P s t x) := by
  obtain ⟨f,h,r⟩ := a
  refine ⟨_,(h.mul h.inv).sub (Term.const 1),fun s t x => ?_⟩
  change _ ↔ ¬P s t x
  rw [←r]
  by_cases e : f s t x=0
  · simp [e]
  simp [e]

end Rule

end
end Three.SampleTerm
