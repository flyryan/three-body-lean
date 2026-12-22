import LockDual

namespace Three.Locked
noncomputable section
open Filter Topology
variable {f g : Curve} {x y u v p q d e : ℝ}

/-! Radius and normalized impulse of the third edge. The formulas
remain regular when the transverse displacement vanishes. -/

def sideX (k w β : ℝ) := 2*(rho k w β)⁻¹
def sideY (k w β : ℝ) := 2*β*(rho k w β*(rho k w β+w))⁻¹

def sideSq (k w β : ℝ) := sideX k w β ^ 2 + sideY k w β ^ 2

namespace Mixed

variable {k z : ℝ} (a : Mixed f 0 p u 0)
include a

lemma ray (e : 0<k*z) :
    Mixed (fun t s=>Locked.rho k z (f t s)) z 0 0 (p*u/z) := by
  have r : z≠0 := right_ne_zero_of_mul e.ne'
  have i : k≠0 := left_ne_zero_of_mul e.ne'
  refine (Mixed.rho i (rho_base e).symm r (constant z) a).values rfl ?_ ?_ ?_ <;> ring

lemma alongX (e : 0<k*z) :
    Mixed (fun t s=>sideX k z (f t s)) (2/z) 0 0 (-2*p*u/z^3) := by
  have r : z≠0 := right_ne_zero_of_mul e.ne'
  refine (((a.ray e).inv r).scale 2).values ?_ ?_ ?_ ?_ <;> ring

lemma alongY (e : 0<k*z) :
    Mixed (fun t s=>sideY k z (f t s)) 0 (p/z^2) (u/z^2) 0 := by
  have r : z≠0 := right_ne_zero_of_mul e.ne'
  have n : z+z≠0:=by rw [←two_mul]; exact mul_ne_zero (by norm_num) r
  have S:=a.ray e
  have I:=(S.mul (S.add (constant z))).inv (mul_ne_zero r n)
  refine ((a.scale 2).mul I).values ?_ ?_ ?_ ?_ <;>
    simp only [zero_mul,mul_zero,add_zero,zero_add,zero_div,neg_zero] <;> field_simp <;> ring

lemma squared (e : 0<k*z) :
    Mixed (fun t s=>sideSq k z (f t s)) (4/z^2) 0 0 (-6*p*u/z^4) := by
  refine ((a.alongX e).sqr.add (a.alongY e).sqr).values ?_ ?_ ?_ ?_ <;> ring

end Mixed

def lateralSum (k z h α β : ℝ) :=
  lateral k z h α β+lateral k z h (-α) (-β)
def verticalGap (k z h α β : ℝ) :=
  vertical k z h α β-vertical k z h (-α) (-β)
def meeting (k z h α β : ℝ) :=
  lateralSum k z h α β*sideX k (z-h) (h*α+β) +
  verticalGap k z h α β*sideY k (z-h) (h*α+β)

variable {z r k h : ℝ} {j l : Curve}
namespace Mixed
variable (a : Mixed j 0 p u 0) (b : Mixed l 0 q v 0)
include a b

lemma radialArg (h : ℝ) :
    Mixed (fun t s=>h*j t s+l t s) 0 (h*p+q) (h*u+v) 0 := by
  simpa only [mul_zero,add_zero] using (a.scale h).add b

lemma xSum (n : k≠0) (c : r=Locked.rho k z 1) (w : r≠0) (h : ℝ) :
    Mixed (fun t s=>lateralSum k z h (j t s) (l t s))
      (2*(-h+(1+h*z)/r)) 0 0 (2*(-2*h*q*v+east z r h p q u v)) := by
  refine ((a.lateral_jet b n c w h).add (a.opposite.lateral_jet b.opposite n c w h)).values
    ?_ ?_ ?_ ?_
  · ring
  · ring
  · ring
  · unfold east leaf part
    ring

lemma yGap (n : k≠0) (c : r=Locked.rho k z 1) (w : r≠0) (h : ℝ) :
    Mixed (fun t s=>verticalGap k z h (j t s) (l t s))
      0 (2*(-q+north z r h p q)) (2*(-v+north z r h u v)) 0 := by
  refine ((a.vertical_jet b n c w h).sub (a.opposite.vertical_jet b.opposite n c w h)).values
    ?_ ?_ ?_ ?_
  · ring
  · unfold north;ring
  · unfold north;ring
  · unfold leaf part;ring

lemma meeting_jet (n : k≠0) (c : r=Locked.rho k z 1) (w : r≠0) (e : 0<k*(z-h)) :
    Mixed (fun t s=>meeting k z h (j t s) (l t s))
      (4*(-h+(1+h*z)/r)/(z-h)) 0 0 (4*axis z r h p q u v) := by
  have G:=a.radialArg b h
  refine (((a.xSum b n c w h).mul (G.alongX e)).add
    ((a.yGap b n c w h).mul (G.alongY e))).values ?_ ?_ ?_ ?_
  · ring
  · ring
  · ring
  · unfold axis
    ring

end Mixed

end
end Three.Locked
