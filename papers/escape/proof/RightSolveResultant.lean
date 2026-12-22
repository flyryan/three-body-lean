import RightMassFinal

/-! Two quadratic equations with no common root in any extension. -/
namespace Three.RightSolve
noncomputable section
open Three RatioLocal RightMass
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {g : E}


lemma zero (l : a*r^2+b*r+c=0) (m : d*r^2+e*r+f=0) :
    (a*f-c*d)^2-(a*e-b*d)*(b*f-c*e)=0 := by
  have s : a*f-c*d= -(a*e-b*d)*r := by linear_combination a*m-d*l
  have t : b*f-c*e=(a*e-b*d)*r^2 := by linear_combination b*m-e*l
  rw [s,t]
  ring

theorem incompatible [CharZero E] (u : Allowed a h)
    (l : (3*a+h-2)*r^2+(5*h-25)*r+(22-18*a+4*h)=0)
    (m : (2*(a+6))*r^2+(a+6)*r+(9-6*a)=0) : False := by
  apply mul_ne_zero (mul_ne_zero (by norm_num : (5:E)≠0) u.three) u.cubic
  unfold RightMass.check
  linear_combination zero l m

end
end Three.RightSolve
