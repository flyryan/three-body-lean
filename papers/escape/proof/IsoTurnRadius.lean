import IsoTurnSpin

/-! Inverse base radius and signed normal component before rescaling the time. -/
namespace Three.IsoTurn
noncomputable section
open IsoBinet
variable {E : Type} [Field E] {F : E → E} {B H U W : V E}
  {s q t x r M κ j : E}


variable (a : Frame F B H U W s q t x)
include a

lemma Frame.radius [CharZero E] : B ⋆₃ U=x*F x := by
  have b:=congrArg F a.size
  rw [dif_dot a.law,a.base,dot_comm U B,sq,prodD a.law] at b
  linear_combination b/2

lemma Frame.radial [CharZero E] (h : j^2=spinSq B U) :
    x^3*F (F x)=s*x^4+j^2 := by
  have b:=congrArg F a.radius
  rw [dif_dot a.law,a.base,a.acceleration,dot_mul,a.size,prodD a.law] at b
  rw [h,spinSq,cross_sq,a.size,a.radius]
  linear_combination -x^2*b

lemma Frame.above :
    F (F ((B ×₃ U) ⋆₃ H))=q*((B ×₃ U) ⋆₃ H) := by
  rw [dif_dot a.law,a.normal,a.altitude,zero_dot,zero_add,dif_dot a.law,a.normal,a.mixed,
    zero_dot,zero_add,dot_add,dot_mul,dot_mul,cross_dot_l,mul_zero,add_zero]

end
end Three.IsoTurn
