import AspectNormalize

/-! Two polynomial squared lengths obtained by expanding the force in the side basis. -/
namespace Three.Aspect
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H C P N : Idx → E}
  {o : V E} {L I : E → E} {k s z : E} {r f : Edge → E}


def gram (u v x y : E) := x^2*u^2+y^2*v^2+x*y*(1-u^2-v^2)

def size2 (m : Data) (g : ℝ →+* E) (u v : E) :=
  g (m.m₁*m.m₂)*u^2+g (m.m₂*m.m₃)*v^2+g (m.m₁*m.m₃)

def shift2 (m : Data) (g : ℝ →+* E) (a u v : E) :=
  2*a*(-(g m.mass)*
    (g (m.m₁*m.m₂)*v^3*u^2+g (m.m₂*m.m₃)*u^3*v^2+g (m.m₁*m.m₃)*(u^3*v^3)))

def left (m : Data) (g : ℝ →+* E) (a u v : E) :=
  gram u v (size2 m g u v*aa m g (coeff u v)+shift2 m g a u v)
    (size2 m g u v*ab m g (coeff u v))

def right (m : Data) (g : ℝ →+* E) (a u v : E) :=
  gram u v (size2 m g u v*ba m g (coeff u v))
    (size2 m g u v*bb m g (coeff u v)+shift2 m g a u v)

def test (m : Data) (g : ℝ →+* E) (a s t u v : E) :=
  s*left m g a u v-t*right m g a u v

lemma expand {u v : E} (h : Model Q u v) (x y : E) :
    (x • Ruler.x Q+y • Ruler.y Q) ⋆₃ (x • Ruler.x Q+y • Ruler.y Q)=gram u v x y := by
  have i : Ruler.x Q ⋆₃ Ruler.x Q=u^2 := h.1
  have j : Ruler.y Q ⋆₃ Ruler.y Q=v^2 := h.2.1
  have k : (Ruler.x Q+Ruler.y Q) ⋆₃ (Ruler.x Q+Ruler.y Q)=1 := h.2.2
  simp only [gram,add_dot,dot_add,mul_dot,dot_mul,dot_comm (Ruler.y Q) (Ruler.x Q),i,j] at k ⊢
  linear_combination x*y*k

end
end Three.Aspect
