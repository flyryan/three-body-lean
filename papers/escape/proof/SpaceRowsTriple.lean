import SpaceRowsForm

/-! The first three observations at a simultaneous zero exclude every projective direction. -/
namespace Three.SpaceRows
noncomputable section
open Three RatioLocal 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s}


variable [CharZero E]

lemma exclude (z : -12*t-54*w+12*x=0)
    (i : a=3*w-x)
    (j : b= -2*w^2-18*t*w-4*t^2+3*t*x)
    (k : c=(-2*w-3*t)*x)
    (i₁ : d= -a*w+3*b-c)
    (j₁ : e= -4*w*b-18*t*b+3*t*c-t*a*x)
    (k₁ : f=(t*a-2*b)*x+(-2*w-3*t)*c)
    (u : -6*a*w-54*b-2*a*x+12*c=0)
    (v : 24*t*a^2-6*d*w-12*a*b-54*e-2*d*x-4*a*c+12*f=0) :
    t=0 ∧ w=0 := by
  have h : x=t+9*w/2:=by linear_combination z/12
  subst d e f
  subst a b c
  subst x
  have y : t^4=0 := by
    linear_combination (105*w^2+577*t*w+982*t^2)/320*u+(15*w+46*t)/320*v
  have l:=eq_zero_of_pow_eq_zero y
  subst t
  refine ⟨rfl,?_⟩
  apply eq_zero_of_pow_eq_zero (n:=2)
  linear_combination 2*u/45

end
end Three.SpaceRows
