import ExitPlaneColumn

/-! An alternating volume and the force determinant. -/
namespace Three.ExitPlane
noncomputable section
open RealPhase ImpulseGeometry ImpulseSieve 
variable {q v w : Point} {m : Data} {δ h t : ℝ} {i j : Edge}


def blade {K : Type} [CommRing K] (p q : Edge→K) : Edge→K
  | .x => p .y*q .z-p .z*q .y
  | .y => p .z*q .x-p .x*q .z
  | .z => p .x*q .y-p .y*q .x

def weigh {K : Type} [CommRing K] (p q : Edge→K) :=
  p .x*q .x+p .y*q .y+p .z*q .z

def vol {K : Type} [CommRing K] (p q r : Edge→K) := weigh (blade p q) r

def det (m : Data) (v : Point) :=
  vol (col m v v .x) (col m v v .y) (col m v v .z)

lemma factor (m : Data) (v : Point) :
    det m v =
      -(pole v ⋆₃ pole v)*(m.m₁+m.m₂+m.m₃)*
      (m.m₁*m.m₂*speed v .x + m.m₂*m.m₃*speed v .y + m.m₁*m.m₃*speed v .z) := by
  simp only [det,vol,weigh,blade,col,coupling,Data.leftMass,Data.rightMass,
    speed,norm2,pole,cross_sq,at_z,dot_add,add_dot,dot_comm (edgeAt v .y) (edgeAt v .x)]
  ring

lemma Scalene.nonsing (p : Scalene v) (m : Data) : det m v≠0 := by
  rw [factor]
  have a:=m.h₁
  have b:=m.h₂
  have c:=m.h₃
  have x:=p.positive .x
  have y:=p.positive .y
  have z:=p.positive .z
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (self_ne p.open_area)) (by positivity))
    (by positivity)

end
end Three.ExitPlane
