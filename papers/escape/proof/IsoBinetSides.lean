import IsoBinetRadial

/-! The signed side equation supplies both logarithmic derivatives without choosing roots. -/
namespace Three.IsoBinet
noncomputable section
open IsoOrder
variable {E : Type*} [Field E] {D : E → E} {v z b R t κ c L w A q : E}


lemma first [CharZero E] (d : Law D) (k : A^3*b^2=64) :
    3*D A*b+2*A*D b=0 := by
  have t : A^3*b^2≠0:=k.symm ▸ (by norm_num : (64:E)≠0)
  have a : A≠0:=fun e=>t (by rw [e];ring)
  have y : b≠0:=fun e=>t (by rw [e];ring)
  have f:=congrArg D k
  simp only [show A^3=A*A*A by ring,sq,prodD d,LineWall.digit d] at f
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 a) y)
  linear_combination f

lemma second [CharZero E] (d : Law D) (k : A^3*b^2=64) :
    4*A^2*D (D b)=(15*(D A)^2-6*A*D (D A))*b := by
  have a:=first d k
  have t:=congrArg D a
  simp only [prodD d,d.add,LineWall.digit d,d.zero] at t
  linear_combination 2*A*t-5*D A*a

def raw (D : E → E) (v c κ A : E) :=
  -6*(A*D (D A))+15*(D A)^2-24*v*A*D A+(8*(1+κ)*(v^2-c)+16*c+4)*A^2

theorem product [CharZero E] (d : Law D) (k : A^3*b^2=64)
    (e : 1+4*c=D (D b)+4*v*D b+(2*(1+κ)*(v^2-c)+1+4*c)*b) :
    4*A^2*(1+4*c)=raw D v c κ A*b := by
  unfold raw
  linear_combination 4*A^2*e+second d k+8*v*A*first d k

theorem cleared [CharZero E] (d : Law D) (k : A^3*b^2=64)
    (e : 1+4*c=D (D b)+4*v*D b+(2*(1+κ)*(v^2-c)+1+4*c)*b) :
    (1+4*c)^2*A^7=4*(raw D v c κ A)^2 := by
  have t:=congrArg (fun u : E=>u^2) (product d k e)
  linear_combination A^3/16*t+(raw D v c κ A)^2/16*k

end
end Three.IsoBinet
