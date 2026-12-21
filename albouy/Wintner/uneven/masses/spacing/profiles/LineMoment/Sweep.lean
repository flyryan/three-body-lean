module

public import LineMoment.Net
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace LineMoment

/-! The same equal sums hold after multiplying every edge by its slope.
After an affine change the first two heights are zero. -/
structure Sweep (u v a b c d e f p q : ℝ) : Prop extends Net u v a b c d e f where
  nonzero : a≠0
  distinct : p≠0 ∨ q≠0
  short : c*((q-p)/v) = d*(p/(1+u)) + e*(q/(u+v))
  full : c*((q-p)/v) = f*(q/(1+u+v)) + b*(p/u)

namespace Sweep
variable {u v a b c d e f p q : ℝ} (h : Sweep u v a b c d e f p q)
include h

lemma first : (u+v)*P u v*p + (1+u)*Q u v*q=0 := by
  have x:=h.hu
  have y:=h.hv
  have i:=h.short
  field_simp at i
  apply mul_left_cancel₀ h.nonzero
  unfold P Q
  linear_combination A u v*i + (1+u)*(u+v)*(p-q)*h.last_ratio +
    v*(u+v)*p*h.left_ratio + v*(1+u)*q*h.right_ratio

lemma second : (1+u+v)*S u v*p + u*T u v*q=0 := by
  have x:=h.hu
  have y:=h.hv
  have i:=h.full
  field_simp at i
  apply mul_left_cancel₀ h.nonzero
  unfold S T
  linear_combination A u v*i + u*(1+u+v)*(p-q)*h.last_ratio +
    v*(1+u+v)*p*h.middle_ratio + v*u*q*h.long_ratio

lemma det : pivot u v=0 := by
  rcases h.distinct with i|i
  · apply mul_right_cancel₀ i
    unfold pivot
    linear_combination u*T u v*h.first - (1+u)*Q u v*h.second
  · apply mul_right_cancel₀ i
    unfold pivot
    linear_combination (u+v)*P u v*h.second - (1+u+v)*S u v*h.first

theorem reflect : v=1 ∧ b=0 ∧ c= -a ∧ f=0 ∧ p=q := by
  have eq:=gaps h.hu h.hv h.det
  obtain ⟨z,r,s⟩:=h.mirrors eq
  refine ⟨eq,z,r,s,?_⟩
  have w:=h.full
  rw [eq,z,s,r,zero_mul,zero_mul,add_zero,div_one] at w
  exact (sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_left (neg_ne_zero.mpr h.nonzero))).symm
end Sweep

end LineMoment
