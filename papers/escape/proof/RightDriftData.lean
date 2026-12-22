import RightFactorFinal

/-! Normalize the first corrections to the angular equation. -/
namespace Three.RightDrift
noncomputable section
open Three RatioLocal RightNear RightRows RightSheet RightFactor
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E} {G₁ C₁ L₁ Y₁ B₁ D₁ f₁ q₁ K₀ L₀ A₀ C₀ B₀ D₀ i₀ j₀ k₀ l₀ m₀ p₀ l m : E} {A₁ : E}
variable [CharZero E]


structure Corrections (H : E → E) (n y i f₁ q₁ u q A₁ C₁ D₁ : E) : Prop where
  alpha : u*A₁= -(n*f₁+H f₁)
  gamma : 2*u*C₁=2*i-y-2*f₁
  delta : D₁=A₁*q-(n+2)*q₁-H q₁

lemma corrections (H : E → E) (n y i f₁ q₁ q : E) (v : u≠0) :
    ∃ A₁ C₁ D₁, Corrections H n y i f₁ q₁ u q A₁ C₁ D₁ :=
  ⟨_,_,_,mul_div_cancel₀ _ v,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) v),rfl⟩

variable (u₀ : Feed H t a b e d B S n A y i o)
  (v₀ : Parts H a d B S n A y i C f₁ q₁ u q)
  (w₀ : Corrections H n y i f₁ q₁ u q A₁ C₁ D₁)
include u₀ v₀ w₀

lemma alpha : (t^2*u)*(-2+S*A₁)= -H (t^2*u) := by
  have h:=u₀.clk.law
  have w:=congrArg H (show 2*u=B+2*(S*f₁) by rw [v₀.radial];ring)
  have tw : H 2=0:=by rw [show (2:E)=1+1 by norm_num,h.add,h.one,zero_add]
  rw [prodD h 2,h.add,prodD h 2,prodD h S,u₀.rate,u₀.base,tw] at w
  rw [prodD h (t^2),pow_two,prodD h t,u₀.clk.moves]
  linear_combination t^2/2*w+t^2*S*w₀.alpha

lemma gamma : (t^2*u)*(1+S*C₁)=(e-b*t^2)/2 := by
  rw [u₀.off,u₀.cross]
  linear_combination t^2*S/2*w₀.gamma+t^2*v₀.radial

lemma theta : (t^2*u)*(-2+S*D₁)= -H (t^2*u*q) := by
  have h:=u₀.clk.law
  have b₁: H q=S*(n*q₁+H q₁):=by
    rw [v₀.drift,h.add,h.one,prodD h,u₀.rate]
    ring
  rw [prodD h (t^2*u),b₁]
  linear_combination q*alpha u₀ v₀ w₀+t^2*u*S*w₀.delta+2*t^2*u*v₀.drift

end
end Three.RightDrift
