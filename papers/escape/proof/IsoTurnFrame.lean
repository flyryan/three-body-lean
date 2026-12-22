import IsoBinetFinal

/-! Two orthogonal moving vectors with a triangular system of accelerations. -/
namespace Three.IsoTurn
noncomputable section
open IsoBinet
variable {E : Type} [Field E] {F : E → E} {B H U W : V E}
  {s q t x r M κ j : E}


structure Frame (F : E → E) (B H U W : V E) (s q t x : E) : Prop where
  law : Law F
  base : F ∘ B=U
  altitude : F ∘ H=W
  acceleration : F ∘ U=s • B
  mixed : F ∘ W=q • H+(t*(q-s)) • B
  fixed : F t=0
  right : B ⋆₃ H=0
  size : B ⋆₃ B=x^2
  nx : x≠0

variable (a : Frame F B H U W s q t x)
include a

lemma Frame.first : B ⋆₃ W= -(U ⋆₃ H) := by
  have b:=congrArg F a.right
  rw [dif_dot a.law,a.base,a.altitude,a.law.zero] at b
  linear_combination b

lemma Frame.second : 2*(U ⋆₃ W)= -t*(q-s)*x^2 := by
  have b:=congrArg F a.first
  rw [a.law.neg,dif_dot a.law,dif_dot a.law,a.base,a.altitude,a.acceleration,a.mixed,
    dot_add,dot_mul,dot_mul,mul_dot,a.right,a.size] at b
  linear_combination b

lemma Frame.first_rate : F (U ⋆₃ H)=U ⋆₃ W := by
  rw [dif_dot a.law,a.acceleration,a.altitude,mul_dot,a.right,mul_zero,zero_add]

lemma Frame.second_rate : F (U ⋆₃ W)=(q-s)*(U ⋆₃ H)+t*(q-s)*(B ⋆₃ U) := by
  rw [dif_dot a.law,a.acceleration,a.mixed,dot_add,mul_dot,dot_mul,dot_mul,
    a.first,dot_comm U B]
  ring

lemma Frame.normal : F ∘ (B ×₃ U)=0 := by
  rw [dif_cross a.law,a.base,a.acceleration,cross_self,cross_scaled,cross_self,
    smul_zero,add_zero]

end
end Three.IsoTurn
