import TurnMotionCharge

/-! The scaled derivative of a reduced motion transports its velocity ratio. -/
namespace Three.TurnMotion
noncomputable section
open ZPlane LinePole LogPole IsoConic IsoRatio
variable {E : Type*} [Field E] [CharZero E] {F : E → E}
  {x y u v d α β γ P Q I k j T σ B : E}


theorem norm (m : Orbit F x y u v d α β γ P Q) (g : area x y u v≠0) :
    x^2+y^2≠0 := by
  intro l
  have j:=congrArg F l
  rw [m.law.add,powerD m.law,powerD m.law,m.left,m.right,m.law.zero] at j
  norm_num at j
  apply mul_ne_zero m.nx g
  rw [area]
  linear_combination v*l-y*j/2

theorem transport {L : Type*} [Field L] {ρ : L →+* E} {D Z : L → L} {A₀ H : L}
    (m : Orbit F x y u v d α β γ P Q) (w : area x y u v≠0)
    (a : IsoConic.Cover I k j x y d T) (t : F I=0)
    (read : ρ A₀=IsoConic.A k j T)
    (image : ρ H=vel I u v*bar I u v) (n : H≠0)
    (hom : ρ (Z H)=(-potential α β x d+amount P Q x y)/2)
    (coeff : ∀ b, IsoTransport.scaled F (down I x y) (bar I u v) (ρ (D A₀)) (ρ b)
      = ρ (IsoResidue.along D Z A₀ b)+vel I u v/bar I u v*ρ (D b)) :
    LineMinimal.Transport ρ D (IsoResidue.along D Z A₀)
      (IsoTransport.scaled F (down I x y) (bar I u v) (ρ (D A₀))) (vel I u v/bar I u v) H := by
  have e:=(map_ne_zero_iff _ ρ.injective).mpr n
  rw [image] at e
  apply IsoTransport.transport (h:=ρ (Z H)+vel I u v*bar I u v) m.law coeff image
    (left_ne_zero_of_mul e) (right_ne_zero_of_mul e)
  · rw [read,←show up I x y/down I x y=IsoConic.A k j T by rw [a.upper,mul_div_cancel_left₀ _ a.nz]]
    rw [kinetic a.sq] at e
    exact difference a.sq w (norm m w) (fun z=>e (by rw [z,zero_div]))
  · rw [add_sub_cancel_right]
  rw [read,physical m a t,add_sub_cancel_right,hom]
  ring

end
end Three.TurnMotion
