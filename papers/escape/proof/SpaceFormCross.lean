import SpaceFormCoefficients

/-! Compare the differentiated torque and mixed kinetic identities. -/
namespace Three.SpaceForm
noncomputable section
open Three RatioLocal SpaceRows 
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E}


variable (h₀ : Laws H c η A C M N ρ W x j U T)

include h₀ in
lemma energy (v₀ : Coeff H c η A C M N α β γ θ K L f q) :
    U+(M+A*c)*x/2=α*ρ+β*W+γ*x+θ := by
  have j₁:=v₀.angle h₀
  have d:=congrArg H j₁
  rw [h₀.law.add,prodD h₀.law] at d
  apply mul_left_cancel₀ v₀.f_ne
  linear_combination h₀.spin-d-f*h₀.radial-W*j₁-ρ*v₀.alpha-W*v₀.beta-x*v₀.gamma-v₀.theta

include h₀ in
lemma compare :
    η*(H W-4*ρ^2+2*W^2+6*W+4+4*(U+(M+A*c)*x/2))=
      (A*(1-c^2)*(ρ-3)+2*η*(M-c*A)+2*(N+C*c)*j+H A*(1-c^2))*x := by
  have d:=congrArg H h₀.cross
  have t:H 2=0:=by rw [show (2:E)=1+1 by norm_num,h₀.law.add,h₀.law.one,zero_add]
  rw [prodD h₀.law 2,t,h₀.law.sub T,prodD h₀.law c U,h₀.rate,
    h₀.law.sub,prodD h₀.law η,h₀.step,h₀.law.add,h₀.law.add,t,
    prodD h₀.law 2,t,prodD h₀.law (A*(1-c^2)),prodD h₀.law A,
    h₀.law.sub,h₀.law.one,pow_two,prodD h₀.law c,h₀.rate] at d
  rw [h₀.radial,h₀.weight,h₀.product,h₀.kinetics] at d
  linear_combination -d+2*(ρ-W)*h₀.cross

end
end Three.SpaceForm
