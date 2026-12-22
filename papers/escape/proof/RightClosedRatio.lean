import RightLiftFinal

/-! The mass parameter in the positive row is constant. -/
namespace Three.RightClosed
noncomputable section
open Three RatioLocal LineValue SpaceRows RightMass RightPhysical
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {ρ J U T W B : E}


lemma same [CharZero E] (l : Law H) (k : H B=0) (j : H h=0) (n : B≠0)
    (p : 2*B*a=3*h) : H a=0 := by
  have i:H 2=0:=by rw [show (2:E)=1+1 by norm_num,l.add,l.one,zero_add]
  have v:H 3=0:=by rw [show (3:E)=2+1 by norm_num,l.add,i,l.one,zero_add]
  have e:=congrArg H p
  rw [prodD l,prodD l 2,prodD l 3,i,v,k,j] at e
  apply (mul_eq_zero.mp (show 2*B*H a=0 by linear_combination e)).resolve_left
  exact mul_ne_zero (by norm_num) n

end
end Three.RightClosed
