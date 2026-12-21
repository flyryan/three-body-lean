module

public import LinePencil.Direction

@[expose] public section
noncomputable section
namespace LinePencil
open Four LineMoment
open scoped Matrix Classical
variable {u v p q : ℝ} {m w : Label → ℝ} {a b c d e f : ℝ}

/-- The normalized height is fixed up to a common nonzero multiplier. -/
def W (u v : ℝ) := weights u v (xp u v) (xq u v)
def heights (u v : ℝ) : Label→ℝ := ![0,A u v,A u v+u^4*B u v,K u v*F u v]
def WH (u v : ℝ) (i : Label) := W u v i * heights u v i

lemma labels : ∀ i : Label,i=0 ∨ i=1 ∨ i=2 ∨ i=3:=by decide

def prod (w : Label→ℝ) := w 0*w 1*w 2*w 3
lemma cofactor_identity (m w : Label → ℝ) (i : Label) :
    m i * prod w = w i * LineMoment.lift m w i := by
  rcases labels i with rfl|rfl|rfl|rfl <;> simp only [LineMoment.lift,prod,Matrix.cons_val] <;> ring

namespace Table
variable (h : Table m w u v p q a b c d e f)
include h

lemma scale : ∃ α : ℝ, α≠0 ∧ p=α*xp u v ∧ q=α*xq u v ∧ ∀ i, w i=α*W u v i := by
  let α:=p/xp u v
  have n:=(steeper h.hu h.hv).ne
  have r : p=α*xp u v:=(div_mul_cancel₀ _ n).symm
  have s : q=α*xq u v:=by
    apply mul_right_cancel₀ n
    rw [←h.direction,mul_right_comm α,←r]
  refine ⟨α,fun e=>?_,r,s,?_⟩
  · rw [e,zero_mul] at r s
    exact h.nonline.elim (fun g=>g r) (fun g=>g s)
  intro i
  rw [h.cof,r,s]
  rcases labels i with rfl|rfl|rfl|rfl <;> simp only [W,weights,Matrix.cons_val] <;> ring

lemma pattern (i : Label) : A u v*(LineMoment.lift m w i-LineMoment.lift m w 0)=a*heights u v i := by
  have l:=h.opposite
  rcases labels i with rfl|rfl|rfl|rfl <;> simp only [heights,Matrix.cons_val,K]
  · ring
  · rw [h.a01];ring
  · rw [show LineMoment.lift m w 2-LineMoment.lift m w 0=a+u^4*b from by
      linear_combination h.b12+h.a01]
    linear_combination u^4*l.middle_ratio
  · rw [h.f03]
    linear_combination (1+u+v)^4*l.long_ratio

lemma masses :
    ∃ r s : ℝ, ∀ i,m i=r*W u v i+s*WH u v i := by
  obtain ⟨α,_,_,_,ww⟩:=h.scale
  obtain ⟨a₀,a₁,a₂,a₃⟩:=h.active
  have d:=mul_ne_zero h.opposite.positive.ne'
    (show prod w≠0 from mul_ne_zero (mul_ne_zero (mul_ne_zero a₀ a₁) a₂) a₃)
  refine ⟨α*A u v*LineMoment.lift m w 0/(A u v*prod w),α*a/(A u v*prod w),fun i=>?_⟩
  apply mul_right_cancel₀ d
  rw [add_mul,mul_right_comm (_ / _) (W u v i),div_mul_cancel₀ _ d,
      mul_right_comm (_ / _) (WH u v i),div_mul_cancel₀ _ d,
      mul_left_comm (m i),cofactor_identity,ww]
  unfold WH
  linear_combination α*W u v i*h.pattern i

end Table

end LinePencil
