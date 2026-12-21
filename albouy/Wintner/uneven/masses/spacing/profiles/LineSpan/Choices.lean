module

public import LineSpan.Count
public import LineSpan.Eight
public import LineSpan.Nine
public import LineSpan.Resultant

@[expose] public section
noncomputable section
namespace LineSpan
open scoped Matrix Classical
open LineJet LineJet.Expr


lemma cubic_value (E : Env) :
    504000 * val (edge E 0 0) cubic = first (E 13) (E 17) (E 19) := by
  simp only [cubic,first,eval_add,eval_mul,eval_rat,eval_pow,atom13,atom17,atom19]
  push_cast
  ring

set_option maxHeartbeats 800000 in
lemma quartic_value (E : Env) :
    28224000 * val (edge E 0 0) quartic = second (E 13) (E 17) (E 19) := by
  simp only [quartic,second,eval_add,eval_mul,eval_rat,eval_pow,atom13,atom17,atom19]
  push_cast
  ring

/-- For any fixed second-moment basis with positive first and last rates,
the half-shear determinant constraints leave at most four multipliers.
Each candidate fixes the pitch and squared height as well. -/
theorem four (E : Env) (hl : 0<E 13) (hk : 0<E 19) :
    ∃ R : Finset ℝ,R.card≤4 ∧ ∀ a p w,Accepts E a p w →
      a∈R ∧ p=slope E a ∧ w=width E a := by
  rcases nonzero (n:=E 17) hl hk with h|h
  · rw [← cubic_value E] at h
    obtain ⟨R,r,u⟩:=bound (right_ne_zero_of_mul h) cubic_checked
    exact ⟨R,r.trans (by decide),u⟩
  · rw [← quartic_value E] at h
    exact bound (right_ne_zero_of_mul h) quartic_checked

end LineSpan
