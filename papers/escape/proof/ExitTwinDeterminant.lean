import ExitTwinRows

/-! The determinant is twice the square of the sum of the signed weights. -/
namespace Three.ExitTwin
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitQuartic ExitHermite ExitPair
variable {K E : Type} [Field K] [Field E] [CharZero K]
  {D : E → E} {s X Y : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h u v w c q m x y z : K}
  {A B n : K}


theorem independent (d : A+B≠0) (l : A*(2*x)+B*(x-y)=0)
    (r : A*(y-x)+B*(2*y)=0) : x=0 ∧ y=0 := by
  have t:=mul_ne_zero (by norm_num : (2:K)≠0) (pow_ne_zero 2 d)
  constructor
  · apply (mul_eq_zero.mp (show 2*(A+B)^2*x=0 from ?_)).resolve_left t
    linear_combination (A+2*B)*l+B*r
  apply (mul_eq_zero.mp (show 2*(A+B)^2*y=0 from ?_)).resolve_left t
  linear_combination A*l+(2*A+B)*r

theorem cancel (p : sep 1 b h) (d : A+B≠0)
    (m n x y : K) (r : Row K) (s : r=A • first b h m x y+B • second b h n x y)
    (e : allowed 1 b h (r 0) (r 1) (r 2)) : x=0 ∧ y=0 := by
  have t:=ExitHermite.cancel e
  have u:=ExitHermite.opposite e
  rw [s,combine,first_plus p.2.1,second_plus p.2.1] at t
  rw [s,combine,first_minus p.2.1,second_minus p.2.1] at u
  apply independent d
  · apply (mul_eq_zero.mp (show coeff b h*(A*(2*x)+B*(x-y))=0 from ?_)).resolve_left (nonzero p)
    linear_combination t
  apply (mul_eq_zero.mp (show coeff b h*(A*(y-x)+B*(2*y))=0 from ?_)).resolve_left (nonzero p)
  linear_combination u

end
end Three.ExitTwin
