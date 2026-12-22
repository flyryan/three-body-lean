import TurnSignedFinal

/-! Reduced equations. The independent variable is physical time. -/
namespace Three.TurnMotion
noncomputable section
open ZPlane LinePole LogPole IsoConic IsoRatio
variable {E : Type*} [Field E] [CharZero E] {F : E → E}
  {x y u v d α β γ P Q I k j T σ B : E}


structure Orbit (F : E → E) (x y u v d α β γ P Q : E) : Prop where
  law : Law F
  nx : x≠0
  ny : y≠0
  nd : d≠0
  ax : F α=0
  bx : F β=0
  gx : F γ=0
  px : F P=0
  qx : F Q=0
  dist : d^2=x^2+γ*y^2
  left : F x=u
  right : F y=v
  first : F u= -α/x^2-β*x/d^3+P/x^3
  second : F v= -β*γ*y/d^3+Q/y^3

def Spin (P Q σ B : E) :=
  (Q=0 ∧ σ= -1 ∧ B= -P) ∨ (P=0 ∧ σ=1 ∧ B=Q)

def potential (α β x d : E) := α/x+β/d
def amount (P Q x y : E) := P/x^2+Q/y^2
def energy (x y u v d α β P Q : E) := (u^2+v^2+amount P Q x y)/2-potential α β x d

variable (m : Orbit F x y u v d α β γ P Q)
include m

theorem distance : d*F d=x*u+γ*y*v := by
  have e:=congrArg F m.dist
  rw [powerD m.law,m.law.add,powerD m.law,m.left,prodD m.law γ,m.gx,powerD m.law,m.right] at e
  norm_num at e
  linear_combination e/2

omit [CharZero E] in
theorem contraction : x*F u+y*F v= -potential α β x d+amount P Q x y := by
  rw [m.first,m.second,potential,amount]
  field_simp [m.nx,m.ny,m.nd]
  linear_combination x^2*y^2*β*m.dist

end
end Three.TurnMotion
