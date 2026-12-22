import IsoTurnRadius

/-! Change of derivative to the angle of the base. -/
namespace Three.IsoTurn
noncomputable section
open IsoBinet
variable {E : Type} [Field E] {F : E → E} {B H U W : V E}
  {s q t x r M κ j : E}


def angle (F : E → E) (x j : E) (b : E) := x^2/j*F b

def slope (U H : V E) (t j : E) := (U ⋆₃ H)/(t*j)
def high (B U H : V E) (x j : E) := ((B ×₃ U) ⋆₃ H)/x/j

lemma angle_law (d : Law F) (x j : E) : Law (angle F x j) where
  add a b := by rw [angle,angle,angle,d.add,mul_add]
  mul a b := by
    change x^2/j*F (a*b)=x^2/j*F a*b+a*(x^2/j*F b)
    rw [prodD d]
    ring

lemma angle_fixed {u : E} (k : F u=0) : angle F x j u=0 := by
  rw [angle,k,mul_zero]

lemma divided (d : Law F) {u a : E} (g : F a=0) (n : a≠0) :
    F (u/a)=F u/a := by rw [IsoRatio.quotient d n,g,mul_zero,zero_div,sub_zero]

lemma height_step (d : Law F) (k : F j=0) (n : j≠0) (b : x≠0) (u : E) :
    angle F x j (u/x/j)=(x*F u-F x*u)/j^2 := by
  rw [angle,divided d k n,IsoRatio.quotient d b]
  field_simp

lemma height_second (d : Law F) (k : F j=0) (n : j≠0) (b : x≠0) (u : E) :
    angle F x j (angle F x j (u/x/j))=
      x^2*(x*F (F u)-F (F x)*u)/j^3 := by
  have c : F (j^2)=0:=by rw [sq,prodD d,k];ring
  rw [height_step d k n b,angle,divided d c (pow_ne_zero _ n),d.sub,prodD d,prodD d (F x)]
  field_simp
  ring

end
end Three.IsoTurn
