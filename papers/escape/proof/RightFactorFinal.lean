import RightFactorData

/-! The slope and the offset share their leading factor. -/
namespace Three.RightFactor
noncomputable section
open Three RatioLocal RightNear RightRows RightSheet 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E} {G₁ C₁ L₁ Y₁ B₁ D₁ f₁ q₁ K₀ L₀ A₀ C₀ B₀ D₀ i₀ j₀ k₀ l₀ m₀ p₀ l m : E}


variable [CharZero E] (u₀ : Feed H t a b e d B S n A y i o)
  (v₀ : Parts H a d B S n A y i C f₁ q₁ u q)
include u₀ v₀

lemma coefficient : 2*(a-d)*u= -C := by
  rw [v₀.radial,v₀.base]
  linear_combination S*v₀.first+B*u₀.gap

lemma nonzero : u≠0 := by
  intro h
  apply v₀.torque
  have m:=coefficient u₀ v₀
  rw [h,mul_zero] at m
  exact neg_eq_zero.mp m.symm

omit [CharZero E] in
lemma torque : b*t^2+e=t^2*C := by
  rw [u₀.off,u₀.cross,v₀.base]
  ring

lemma slope : 2*(a-d)*(t^2*u)= -(b*t^2+e) := by
  rw [torque u₀ v₀]
  linear_combination t^2*coefficient u₀ v₀

omit [CharZero E] in
lemma drift : H C=S*(n*y+H y) := by
  have h:=u₀.clk.law
  rw [v₀.base,h.add,h.neg,u₀.base,prodD h,u₀.rate]
  ring

lemma offset : 2*(a-d)*(t^2*u*q)= -H (b*t^2+e)+3*(b*t^2+e)-2*b*t^2 := by
  have h:=u₀.clk.law
  rw [torque u₀ v₀,prodD h (t^2),pow_two,prodD h t,u₀.clk.moves,drift u₀ v₀,v₀.drift,u₀.off]
  linear_combination t^2*(1+S*q₁)*coefficient u₀ v₀-t^2*S*v₀.second-2*t^2*v₀.base

end
end Three.RightFactor
