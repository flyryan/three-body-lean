import LineGapsConstants

/-! Physical time and the two adjacent gap accelerations before differentiating in shape. -/
namespace Three.LineGaps
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {E : Type*} [Field E] [CharZero E] {a b c : ℝ} {k : ℝ →+* E}
  {x y u v J : E} {D : E → E}


structure Motion (k : ℝ →+* E) (D : E → E) (x y u v : E) (a b c : ℝ) : Prop where
  law : Law D
  fixed : ∀ r, D (k r)=0
  nz : x≠0
  left : D x=u
  right : D y=v
  first : x^2*D u=LineBalance.first (k a) (k b) (k c) (y/x)
  second : x^2*D v=LineBalance.second (k a) (k b) (k c) (y/x)

def shapeD (D : E → E) (x J z : E) := (x^2/J)*D z

omit [CharZero E] in
theorem step (m : Motion k D x y u v a b c) (g : x*v-y*u≠0) :
    shapeD D x (x*v-y*u) (y/x)=1 := by
  rw [shapeD,div_eq_mul_inv y,prodD m.law,m.right,LineResidue.inv m.law m.nz,m.left]
  field_simp [m.nz]
  ring

omit [CharZero E] in
theorem area (m : Motion k D x y u v a b c) :
    x*D (x*v-y*u)=turn (k a) (k b) (k c) (y/x) := by
  rw [m.law.sub,prodD m.law,prodD m.law,m.left,m.right,turn,←m.first,←m.second]
  field_simp [m.nz]
  ring

omit [CharZero E] in
theorem fixed (m : Motion k D x y u v a b c) (r : ℝ) :
    shapeD D x J (k r)=0 := by rw [shapeD,m.fixed,mul_zero]

end
end Three.LineGaps
