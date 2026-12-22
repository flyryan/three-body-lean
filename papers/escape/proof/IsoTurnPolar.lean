import IsoTurnHeight

/-! Polar identities for the Newtonian inverse cubes of the base and the paired sides. -/
namespace Three.IsoTurn
noncomputable section
open IsoBinet
variable {E : Type} [Field E] {F : E → E} {B H U W : V E}
  {s q t x r M κ j : E}


variable (a : Frame F B H U W s q t x)
include a

lemma Frame.radial_law [CharZero E] (h : j^2=spinSq B U) (n : j≠0) (b : t≠0)
    (g : x^3*(q-s)=M*(1-(x/r)^3)) :
    2*(1/x)*(-angle F x j (slope U H t j))=(M/j^2)*(1-(x/r)^3) := by
  rw [div_mul_eq_mul_div M,←g]
  field_simp [a.nx]
  linear_combination -a.gap h n b

lemma Frame.acceleration_law [CharZero E] (h : j^2=spinSq B U) (n : j≠0)
    (f : x^3*s= -M*(1+κ*(x/r)^3)) :
    let D:=angle F x j
    D (D (1/x))+1/x=M/j^2*(1+κ*(x/r)^3) := by
  dsimp only
  rw [a.binet h n,div_mul_eq_mul_div]
  congr 1
  linear_combination -f

lemma Frame.side_law (h : j^2=spinSq B U) (n : j≠0) (b : t≠0) (k : r≠0)
    (f : x^2+H ⋆₃ H=4*r^2) :
    (1+t^2*(slope U H t j)^2+(high B U H x j)^2)^3*((x/r)^3)^2=64 := by
  have g:=(a.lengths h n b).trans f
  let A:=1+t^2*(slope U H t j)^2+(high B U H x j)^2
  change A^3*((x/r)^3)^2=64
  calc
    _=(A*x^2)^3/r^6:=by rw [mul_pow,div_pow];ring
    _=_:=by rw [show A*x^2=4*r^2 from g];field_simp;ring

end
end Three.IsoTurn
