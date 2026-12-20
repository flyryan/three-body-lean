import LineWallGeneral

/-! The linear equations at all three binary directions. -/
namespace Three.LineWall
noncomputable section
open ZPlane LogPole LineValue
variable {K : Type*} [Field K] [CharZero K] {a b c w U V d e f : K}


def weight (a b c : K) : K :=
  a^2*b+2*a^2*c+5*a*b^2+a*b*c+2*a*c^2+5*b^2*c+b*c^2

def cap (a c w : K) : K := (2-3*w/2)*(a+c)

/-- U,V are the linear and constant terms of the polynomial part of the mean of B. -/
structure Means (a b c w U V : K) : Prop where
  side : (b+c)*(U-cap a c w)=c*(V+cap a c w-2*c)
  reverse : (a+b)*V=a*(U-2*a)
  outer : (a+c)*(-4*(a+b)+U-2*(b+c)+4*b)+c*(2*(a-c)-U+V+2*c) =
    3*w*(5*b*(a+c)+c^2)/2

theorem Means.balance (h : Means a b c w U V) :
    4*(a+b+c)*(a*c-b*(a+c))=3*w*weight a b c := by
  have g := h.side
  unfold cap at g
  unfold weight
  linear_combination -2*a*g - 2*c*h.reverse + 2*b*h.outer

theorem Means.flat (h : Means a b c 0 U V) (l : b≠0) (t : a+b+c≠0) :
    b*(a+c) = a*c ∧ U=4*(a+c) ∧ V=2*(a+c) := by
  have z := h.balance
  rw [mul_zero,zero_mul] at z
  have r : b*(a+c)=a*c := (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left
    (mul_ne_zero (by norm_num) t))).symm
  have s := h.side
  unfold cap at s
  rw [mul_zero,zero_div,sub_zero] at s
  have p : (b+c)*(U-4*(a+c))-c*(V-2*(a+c))=0 := by
    linear_combination s - 2*r
  have q : (a+b)*(V-2*(a+c))-a*(U-4*(a+c))=0 := by
    linear_combination h.reverse - 2*r
  refine ⟨r,?_,?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero l t)
    linear_combination (a+b)*p+c*q
  apply mul_left_cancel₀ (mul_ne_zero l t)
  linear_combination a*p+(b+c)*q

/-- Only the order-three identities are needed to force equality of the endpoint masses. -/
theorem equal_mass (i : (b+c)*e-2*c*d=16*(b+c)^2*(a+b+c))
    (j : (a+b)*e-2*a*f=16*(a+b)^2*(a+b+c))
    (k : (a+c)*(e-2*f)+2*c*(d-e+f)=16*(a+c)*(a-c)*(a+b+c))
    (l : b ≠ 0) (t : a+b+c ≠ 0) : a=c := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (32:K) ≠ 0) l) t)
  linear_combination i - j + k

theorem impossible (i : e=4*d/3+60) (j : f=4*d/9+100/3)
    (k : e=4*f/3+60) (m : f=(d-e+f)/4+30) : False := by
  have h : (1:K)=0 := by
    linear_combination i/112 - 3*j/70 - 9*k/560 + m/35
  exact one_ne_zero h

end
end Three.LineWall
