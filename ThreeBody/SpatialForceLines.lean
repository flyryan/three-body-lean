module

public import ThreeBody.SpatialForceComponent

/-! # The gravitational acceleration test for each body -/
@[expose] public section
open Set Real
namespace ThreeBody.Exact.Parameters
open ThreeBody.Space ThreeBody.Space.Horizon.RadialTime

variable {p : Parameters} {Q V : Triple 3} {A B C J : Vec 3}

/-- Test all three components of the acceleration of each labeled body. -/
def central (p : Parameters) (Q : Triple 3) :=
  let v := p.bary Q
  p.balanced Q (p.b • l Q) 0 (p.c • f Q) (Q.1-v) &&
  p.balanced Q ((-p.a) • l Q) (p.c • r Q) 0 (Q.2.1-v) &&
  p.balanced Q 0 ((-p.b) • r Q) ((-p.a) • f Q) (Q.2.2-v)

lemma l_point (Q : Triple 3) : point (l Q) = (embed Q).2.1-(embed Q).1 :=
  sub_cast _ _

lemma r_point (Q : Triple 3) : point (r Q) = (embed Q).2.2-(embed Q).2.1 :=
  sub_cast _ _

lemma f_point (Q : Triple 3) : point (f Q) = (embed Q).2.2-(embed Q).1 :=
  sub_cast _ _

lemma first_force (p : Parameters) (Q : Triple 3) :
    p.real.G • weighted (embed Q) (point (p.b • l Q)) (point 0) (point (p.c • f Q)) =
      (p.real.accel (embed Q)).1 := by
  have hz : point (0 : Vec 3) = 0 := by ext i; simp [point]
  rw [weighted,point_scale,point_scale,hz,l_point,f_point,smul_zero,add_zero]
  change p.real.G • (_ + _) = p.real.G • ((p.b:ℝ) • pull _ + (p.c:ℝ) • pull _)
  unfold pull
  module

lemma second_force (p : Parameters) (Q : Triple 3) :
    p.real.G • weighted (embed Q) (point ((-p.a) • l Q)) (point (p.c • r Q)) (point 0) =
      (p.real.accel (embed Q)).2.1 := by
  have hz : point (0 : Vec 3) = 0 := by ext i; simp [point]
  rw [weighted,point_scale,point_scale,hz,l_point,r_point,smul_zero,add_zero,Rat.cast_neg]
  change p.real.G • (_ + _) = p.real.G • ((p.c:ℝ) • pull _ - (p.a:ℝ) • pull _)
  unfold pull
  module

lemma third_force (p : Parameters) (Q : Triple 3) :
    p.real.G • weighted (embed Q) (point 0) (point ((-p.b) • r Q)) (point ((-p.a) • f Q)) =
      (p.real.accel (embed Q)).2.2 := by
  have hz : point (0 : Vec 3) = 0 := by ext i; simp [point]
  rw [weighted,point_scale,point_scale,hz,r_point,f_point,smul_zero,zero_add,
    Rat.cast_neg,Rat.cast_neg]
  change p.real.G • (_ + _) = p.real.G • (-((p.a:ℝ) • pull _) - (p.b:ℝ) • pull _)
  unfold pull
  module

end ThreeBody.Exact.Parameters
