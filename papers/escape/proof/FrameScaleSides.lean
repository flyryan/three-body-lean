import FrameScaleRates

/-! Changes of the angle variables. -/
namespace Three.FrameScale
noncomputable section
open Three.FrameJet _root_.Three.ContactCode
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x C s c z r A b h w : K} {X Y T D : K → K} {L : Subfield K}

variable (u : Normal L x C s A b h X Y T)
include u

lemma secondY (p : 0<x) : hor x Y b=vYb x s b h := by
  have e : Y C= -3*x*b := by
    apply mul_left_cancel₀ (show x+1≠0 by positivity)
    linear_combination u.yC
  have w := u.yz
  simp only [u.dY.add,u.dY.one,prodD u.dY,u.yx,u.ys,e] at w
  simp only [hor,vYb,evalAt]
  linear_combination 4*w

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sideY :
    2*(x+1)*hor x Y A=spin x T C+8*(x+1)^2*((A+1)*s-C*(C*s+(x+1)*b)) := by
  have e := u.yc
  rw [u.dY.add,u.dY.one] at e
  unfold hor spin
  linear_combination 8*(x+1)^2*e

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sideX :
    2*(x+1)*hor x X b=spin x T C+8*(x+1)*(C*(x-1)*(C*s+(x+1)*b)+(A+1)*s)-
      2*(hor x X C*s+C*hor x X s+hor x X x*b) := by
  have e := u.xz
  simp only [prodD u.dX,u.dX.add,u.dX.one] at e
  unfold hor spin
  linear_combination 8*(x+1)*e

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma memberA : A∈L := by
  simpa using L.sub_mem u.basicU L.one_mem

lemma memberB (p : 0<x) : b∈L := by
  have e := L.sub_mem u.basicZ (L.mul_mem u.basicC u.basicS)
  have f : (C*s+(x+1)*b-C*s)/(x+1)=b := by
    rw [div_eq_iff (show x+1≠0 by positivity)]
    ring
  exact f ▸ L.div_mem e (L.add_mem u.basicX L.one_mem)

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma memberH : h∈L := by
  simpa using L.sub_mem u.basicR
    (L.mul_mem u.basicC (L.add_mem (L.add_mem L.one_mem (memberA u)) (L.pow_mem u.basicS 2)))

end
end Three.FrameScale
