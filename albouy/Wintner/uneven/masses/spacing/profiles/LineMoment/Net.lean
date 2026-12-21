module

public import LineMoment.Identity

@[expose] public section
noncomputable section
namespace LineMoment

/-! Relations on six weighted differences, listed in the order
01,12,23,02,13,03. The first spacing is one, the others are u and v. -/
structure Net (u v a b c d e f : ℝ) : Prop where
  hu : 0<u
  hv : 0<v
  left : a+c=d+e
  right : a+c=f+b
  west : L u*d=a+u^4*b
  east : R u v*e=u^4*b+v^4*c
  long : K u v*f=a+u^4*b+v^4*c

namespace Net
variable {u v a b c d e f : ℝ} (h : Net u v a b c d e f)
include h

lemma middle : R u v*(L u-1)*a - u^4*(L u+R u v)*b +
    L u*(R u v-v^4)*c = 0 := by
  linear_combination R u v*L u*h.left + R u v*h.west + L u*h.east

lemma span : (K u v-1)*a - (K u v+u^4)*b + (K u v-v^4)*c = 0 := by
  linear_combination K u v*h.right + h.long

lemma positive : 0<A u v := pos u v h.hu h.hv

lemma middle_ratio : A u v*b=B u v*a := by
  unfold A B
  linear_combination (K u v-v^4)*h.middle - L u*(R u v-v^4)*h.span

lemma last_ratio : A u v*c=C u v*a := by
  unfold A C
  linear_combination (K u v+u^4)*h.middle - u^4*(L u+R u v)*h.span

lemma left_ratio : A u v*d=D u v*a := by
  have g:=h.hu
  apply mul_left_cancel₀ (by unfold L; positivity : L u≠0)
  linear_combination A u v*h.west + u^4*h.middle_ratio - a*across u v

lemma right_ratio : A u v*e=E u v*a := by
  unfold E
  linear_combination -A u v*h.left+h.last_ratio-h.left_ratio

lemma long_ratio : A u v*f=F u v*a := by
  unfold F
  linear_combination -A u v*h.right+h.last_ratio-h.middle_ratio

lemma vanish (x : a=0) : b=0 ∧ c=0 := by
  constructor <;> apply mul_left_cancel₀ h.positive.ne'
  · rw [h.middle_ratio,x,mul_zero,mul_zero]
  · rw [h.last_ratio,x,mul_zero,mul_zero]

lemma mirrors (v1 : v=1) : b=0 ∧ c= -a ∧ f=0 := by
  subst v
  have z : B u 1=0 := by
    unfold B L R
    ring
  have b0 : b=0 := by
    apply mul_left_cancel₀ h.positive.ne'
    rw [h.middle_ratio,z,zero_mul,mul_zero]
  have y : C u 1= -A u 1 := by
    unfold A C L R
    ring
  have c0 : c= -a := by
    apply mul_left_cancel₀ h.positive.ne'
    rw [h.last_ratio,y,neg_mul,mul_neg]
  exact ⟨b0,c0,by linarith [h.right]⟩
end Net

end LineMoment
