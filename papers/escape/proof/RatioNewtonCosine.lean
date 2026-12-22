import RatioNewtonSystem

/-! The Gram equations give the law of cosines in the same ordered field. -/
namespace Three.RatioNewton
noncomputable section
open Three RatioMotion RatioForces
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L : E}


def angle (X Y : V E) (r L : E) := (X ⋆₃ Y)/(L*r^2)

variable (m : Edges D k u v r l w X Y U P) (n : L≠0) (g : l=L*r)
include m n g

omit [CharZero E] g in
lemma Edges.xy : X ⋆₃ (L⁻¹ • Y)=r^2*angle X Y r L := by
  rw [dot_mul,angle]
  have :=m.rx
  field_simp

omit [CharZero E] in
lemma Edges.cosines : (w/r)^2+2*L*angle X Y r L=1+L^2 := by
  have h:=m.zz
  rw [sub_dot,dot_sub,dot_sub,dot_comm Y X,m.xx,m.yy,g] at h
  have :=m.rx
  rw [angle]
  field_simp
  linear_combination -h

omit [CharZero E] in
lemma Edges.motion (h : D L=0) :
    RatioMotion.Motion D X (L⁻¹ • Y) U (L⁻¹ • P) (aa k u v (w/r))
      (bb v L (w/r)) (ee u L (w/r)) (dd k u v L (w/r)) r (angle X Y r L) := by
  refine ⟨m.law,m.rx,m.dx,?_,?_,?_,m.xx,?_,m.xy n⟩
  · rw [m.rescale n h,m.dy]
  · rw [m.du,g,left m.rx m.wz n]
  · rw [m.rescale n h,m.dp,g,right m.rx m.wz n]
  · rw [mul_dot,dot_mul,m.yy,g]
    field_simp

end
end Three.RatioNewton
