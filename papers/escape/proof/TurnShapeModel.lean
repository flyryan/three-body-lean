import TurnBaseFinal

/-! Shape variable, inverse size and squared area rate. -/
namespace Three.TurnShape
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion
variable {E : Type*} [Field E] {F D : E → E} {x y u v d α β γ P Q e T S R w b J s : E}


def N (R : E) := R^2-1
def pull (R : E) := 1-8/R^3
def spin (T S R : E) := T-S/(N R)^2
def cost (γ T S R : E) := γ*T+S/N R
def metric (γ R p : E) :=
  (R^2+(γ-1))*N R*p^2-2*R^2*N R*p+R^4
def sizeRate (D : E → E) (R w : E) := R*D w/w
def rate (α γ J : E) := γ*J^2/α

structure System (D : E → E) (R w b e γ T S h : E) : Prop where
  law : Law D
  step : D R=1
  nr : R≠0
  nw : w≠0
  nn : N R≠0
  nb : b≠0
  speed : D b=2*R*(pull R/w-spin T S R)
  radial : b*(N R*R*D (D w)+D w)+N R*R*D b*D w/2=R^3+e-T*R^3*w
  energy : b*metric γ R (sizeRate D R w)=
    R^4*(2*γ*(h/w^2+(1+e/R)/w)-cost γ T S R)

structure State (F : E → E) (x y u v d α β γ P Q : E) : Prop
    extends Orbit F x y u v d α β γ P Q where
  a : α≠0
  g : γ≠0
  unit : β/α*(γ-1)=8
  moving : area x y u v≠0

variable (m : State F x y u v d α β γ P Q)
include m

lemma shape : N (d/x)=γ*(y/x)^2 := by
  rw [N,div_pow,div_pow,m.dist]
  field_simp [m.nx]
  ring

lemma ratio_time : F (y/x)=area x y u v/x^2 := by
  rw [quotient m.law m.nx,m.left,m.right,area]
  field_simp [m.nx]

theorem distance_time [CharZero E] :
    F (d/x)=γ*(y/x)*(area x y u v/x^2)/(d/x) := by
  have a:=congrArg F (shape m)
  rw [N,m.law.sub,powerD m.law,m.law.one,prodD m.law,m.gx,powerD m.law,ratio_time m] at a
  apply (eq_div_iff (div_ne_zero m.nd m.nx)).mpr
  norm_num at a
  linear_combination a/2

end
end Three.TurnShape
