import IsoTurnSlope

/-! The third coordinate evolves in the fixed normal direction, including the planar limit. -/
namespace Three.IsoTurn
noncomputable section
open IsoBinet
variable {E : Type} [Field E] {F : E → E} {B H U W : V E}
  {s q t x r M κ j : E}


variable (a : Frame F B H U W s q t x)
include a

theorem Frame.vertical [CharZero E] (h : j^2=spinSq B U) (n : j≠0) (b : t≠0) :
    let D:=angle F x j
    let v:=slope U H t j
    let z:=high B U H x j
    D (D z)= -(1+2*D v)*z := by
  dsimp only [high]
  rw [height_second a.law (a.spin h n) n a.nx,a.above]
  field_simp [a.nx]
  linear_combination ((B ×₃ U) ⋆₃ H)*(a.gap h n b-a.radial h)

theorem Frame.binet [CharZero E] (h : j^2=spinSq B U) (n : j≠0) :
    let D:=angle F x j
    D (D (1/x))+1/x= -s*x^3/j^2 := by
  have f : angle F x j (1/x)= -F x/j:=by
    rw [angle,one_div,LineResidue.inv a.law a.nx]
    field_simp [a.nx]
  dsimp only
  rw [f,angle,divided a.law (a.spin h n) n,a.law.neg]
  field_simp [a.nx]
  linear_combination -a.radial h

theorem Frame.lengths (h : j^2=spinSq B U) (n : j≠0) (b : t≠0) :
    (1+t^2*(slope U H t j)^2+(high B U H x j)^2)*x^2=x^2+H ⋆₃ H := by
  have y:=a.volume
  rw [←h] at y
  rw [slope,high]
  field_simp [a.nx]
  linear_combination y

end
end Three.IsoTurn
