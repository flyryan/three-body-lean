import IsoRatioPair

/-! Kinetic coordinates in physical time and the derivative of the signed area factor. -/
namespace Three.IsoRatio
noncomputable section
open ZPlane LogPole LinePole IsoEquation
variable {E : Type*} [Field E] {c : ℝ →+* E} {e : ℝ}
  {F : E → E} {x y u v R α γ : E}


/-- Kinetic coordinates with potential α/x+α*e/(x*R), R²=1+γ(y/x)². -/
structure Motion (c : ℝ →+* E) (e : ℝ) (F : E → E) (x y u v R α γ : E) : Prop where
  law : Law F
  fixed : ∀ t, F (c t)=0
  pos : 0<e
  units : c e*(γ-1)=8
  ax : F α=0
  gm : F γ=0
  na : α≠0
  ng : γ≠0
  nx : x≠0
  nr : R≠0
  shape : R^2-1=γ*(y/x)^2
  left : F x=u
  right : F y=v
  first : x^2*F u=α*radial (c e) R
  second : x^2*F v= -α*c e*γ*(y/x)/R^3

def area (x y u v : E) := x*v-y*u
def size (α γ x J : E) := γ*J^2/(α*x)
def speed (α J u : E) := J*u/α

variable (m : Motion c e F x y u v R α γ)
include m

lemma ratio_time : F (y/x)=area x y u v/x^2 := by
  rw [quotient m.law m.nx,m.left,m.right,area]
  field_simp [m.nx]

theorem torque : x*F (area x y u v)=α*(y/x)*tidal R := by
  rw [area,m.law.sub,prodD m.law,prodD m.law,m.left,m.right]
  have t : x*(u*v+x*F v-(v*u+y*F u))=x^2*F v-(y/x)*(x^2*F u) := by
    field_simp [m.nx]
    ring
  rw [t,m.first,m.second,radial,tidal]
  linear_combination -(α*(y/x)/R^3)*m.units

variable [CharZero E]
theorem radius_time :
    F R = γ*(y/x)*(area x y u v/x^2)/R := by
  have a:=congrArg F m.shape
  rw [m.law.sub,powerD m.law,m.law.one,prodD m.law,m.gm,powerD m.law,ratio_time m] at a
  field_simp [m.nr]
  norm_num at a
  linear_combination a/2

end
end Three.IsoRatio
