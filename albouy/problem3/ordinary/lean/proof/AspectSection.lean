import AspectPolynomial

/-! On the formal slice with second side one, cancel a common square before specializing the first side to zero. -/
namespace Three.Aspect
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] {g : ℝ →+* E} {D : E → E}
  {z w a b s t x y u v : E} {m : Data} {K : Subring E}
open _root_.Three.Stretch


def gap (m : Data) (g : ℝ →+* E) (u : E) :=
  size2 m g u 1*(1-u^3)

def regular (m : Data) (g : ℝ →+* E) (a u : E) :=
  g m.mass*(u*size2 m g u 1+
    2*a*(g (m.m₁*m.m₂)+(g (m.m₂*m.m₃)+g (m.m₁*m.m₃))*u))

def leading (m : Data) (g : ℝ →+* E) (a s t u : E) :=
  let j := gap m g u
  let k := regular m g a u
  s*(u^2*k+(g m.m₁+g m.m₂)*j)^2-
    t*((g m.m₁*j)^2+u^2*k^2+u^2*(g m.m₁*j)*k)

lemma first_row (m : Data) (g : ℝ →+* E) (a u : E) :
    size2 m g u 1*aa m g (coeff u 1)+shift2 m g a u 1=
      -(u^2*regular m g a u+(g m.m₁+g m.m₂)*gap m g u) ∧
    size2 m g u 1*ab m g (coeff u 1)=0 := by
  simp only [shift2,aa,ab,coeff,regular,gap,Data.mass,map_add,one_pow]
  constructor <;> ring

lemma second_row (m : Data) (g : ℝ →+* E) (a u : E) :
    size2 m g u 1*ba m g (coeff u 1)=g m.m₁*gap m g u ∧
    size2 m g u 1*bb m g (coeff u 1)+shift2 m g a u 1= -(u^2*regular m g a u) := by
  simp only [shift2,ba,bb,coeff,regular,gap,Data.mass,map_add,one_pow]
  constructor <;> ring

lemma cancel_square (m : Data) (g : ℝ →+* E) (a s t u : E) :
    test m g a s t u 1=u^2*leading m g a s t u := by
  obtain ⟨i,j⟩ := first_row m g a u
  obtain ⟨l,k⟩ := second_row m g a u
  rw [test,left,right,i,j,l,k]
  simp only [leading,gram]
  ring

end
end Three.Aspect
