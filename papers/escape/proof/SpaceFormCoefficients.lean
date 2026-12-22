import SpaceLimitFinal

/-! After dividing the scaled force coefficients by the sum of the two remote gravitational parameters. -/
namespace Three.SpaceForm
noncomputable section
open Three RatioLocal SpaceRows 
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E}


/-- A,C are the sum and difference of the off-diagonal coefficients.
    M,N are the sum and difference of the diagonal coefficients.
    The equal-edge cosine is c and its logarithmic derivative is η. -/
structure Laws (H : E → E) (c η A C M N ρ W x j U T : E) : Prop where
  law : Law H
  rate : H c=η
  step : H η=2*η
  nz : η≠0
  active : x≠0
  weight : H x=(ρ-2*W-3)*x
  radial : H ρ= -ρ*W+U+(M+A*c)*x/2
  spin : H j= -W*j-(C*(1-c^2)+(N+C*c)*c)*x/2
  linear : 2*A*j=(N+C*c)*ρ+H (N+C*c)+C*η-3*(N+C*c)
  cross : 2*(T-c*U)=η*(2+2*ρ+W)-A*(1-c^2)*x
  kinetics : H U=2*(ρ-W)*U+((M+A*c)*ρ+A*η/2-C*j)*x
  product : H T=2*(ρ-W)*T+(M*(c*ρ+η/2)+N*j+A*ρ)*x

def row (H : E → E) (α β γ θ K L f q S C A η : E) : SpaceRows.Row E :=
  ⟨α,β,γ,θ,K,L,4*β-2*α,H α+(α-4*β)*α-2*θ,H θ+(α-4*β)*θ-4*β,
   α-2*β,H β+(α-4*β)*β-6*β+2*θ,β*K-(γ-S/2)-(S-C*f),
   (α-4*β)*γ+β*L+H (γ-S/2)-3*(γ-S/2)-(A*η/2-C*q)⟩

structure Coeff (H : E → E) (c η A C M N α β γ θ K L f q : E) : Prop where
  nz : A≠0
  f_ne : f≠0
  scale : 2*A*f=N+C*c
  offset : 2*A*q=H (N+C*c)+C*η-3*(N+C*c)
  alpha : f*α= -H f
  beta : f*β= -q
  gamma : f*γ= -(C*(1-c^2)+(N+C*c)*c)/2
  theta : f*θ= -H q
  high : η*K=A*(1-c^2)+2*(N+C*c)*f
  low : η*L= -3*A*(1-c^2)+2*(N+C*c)*q+H A*(1-c^2)+2*η*(M-c*A)

lemma Coeff.angle (v : Coeff H c η A C M N α β γ θ K L f q)
    (h : Laws H c η A C M N ρ W x j U T) : j=f*ρ+q := by
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:E)≠0) v.nz)
  linear_combination h.linear-ρ*v.scale-v.offset

end
end Three.SpaceForm
