import JacobiBilinear

/-! From a linear combination of the Jacobi vectors to a point on the
equator. The squared scalar product formula recovers mass information. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] {a b c d : E}

def scale (a b : E) := (a^2+b^2)/2
def point (a b : E) : V E :=
  ![(b^2-a^2)/(a^2+b^2), -2*a*b/(a^2+b^2),0]

lemma full [CharZero E] (n : scale a b≠0) : a^2+b^2≠0 := by
  intro k
  apply n
  rw [scale,k,zero_div]

lemma point₁ (n : a^2+b^2≠0) :
    (a^2+b^2)*point a b 0=b^2-a^2 := mul_div_cancel₀ _ n
lemma point₂ (n : a^2+b^2≠0) :
    (a^2+b^2)*point a b 1= -2*a*b := mul_div_cancel₀ _ n

lemma identity (n : a^2+b^2≠0) (t : c^2+d^2≠0) :
    (a^2+b^2)*(c^2+d^2)*(point a b ⋆₃ point c d+1)=2*(a*c+b*d)^2 := by
  rw [dot3,show point a b 2=0 from rfl,zero_mul,add_zero]
  linear_combination (c^2+d^2)*point c d 0*point₁ n+(b^2-a^2)*point₁ t+
    (c^2+d^2)*point c d 1*point₂ n+(-2*a*b)*point₂ t

lemma unit (n : a^2+b^2≠0) : point a b ⋆₃ point a b=1 := by
  have k := identity n n
  apply mul_left_cancel₀ (mul_ne_zero n n)
  linear_combination k

lemma split [CharZero E] (n : a^2+b^2≠0) (t : c^2+d^2≠0)
    (h : a*d-b*c≠0) (k : a*c+b*d≠0) :
    (point a b ×₃ point c d) 2≠0 := by
  have s : (a^2+b^2)*(c^2+d^2)*(point a b ×₃ point c d) 2=2*(a*d-b*c)*(a*c+b*d) := by
    change _ * _ * (point a b 0*point c d 1-point a b 1*point c d 0)=_
    linear_combination (c^2+d^2)*point c d 1*point₁ n+(b^2-a^2)*point₂ t-
      (c^2+d^2)*point c d 0*point₂ n-(-2*a*b)*point₁ t
  intro e
  rw [e,mul_zero] at s
  exact mul_ne_zero (mul_ne_zero two_ne_zero h) k s.symm

lemma length [CharZero E] (x y : V E) (s : E) (n : a^2+b^2≠0) :
    (a • x+b • y) ⋆₃ (a • x+b • y)=
      scale a b*(size x y-point a b ⋆₃ shape x y s) := by
  rw [add_dot,dot_add,dot_add,mul_dot,mul_dot,mul_dot,mul_dot,
    dot_mul,dot_mul,dot_mul,dot_mul,dot_comm y x]
  change _=scale a b*(size x y-(point a b 0*(x ⋆₃ x-y ⋆₃ y)+
    point a b 1*(2*(x ⋆₃ y))+0*(2*s)))
  unfold scale size
  linear_combination ((x ⋆₃ x-y ⋆₃ y)/2)*point₁ n+(x ⋆₃ y)*point₂ n

end
end Three.Jacobi
