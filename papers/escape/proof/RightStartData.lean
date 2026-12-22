import RightDriftFinal

/-! Initial terms at a formal zero, including the bound on the error. -/
namespace Three.RightStart
noncomputable section
open Three RatioLocal RightNear RightRows RightSheet RightFactor RightDrift 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E} {G₁ C₁ L₁ Y₁ B₁ D₁ f₁ q₁ K₀ L₀ A₀ C₀ B₀ D₀ i₀ j₀ k₀ l₀ m₀ p₀ l m : E} {A₁ f₀ q₀ y₀ o₀ u₁ v₁ u₂ v₂ : E}


structure Start (G : Clock D s) (H : E → E) (t R B S n A y i o A₀ y₀ i₀ o₀ : E) : Prop where
  step : Step G H R
  base : D B=0
  nz : B≠0
  rate : D n=0
  scale : Near G R S 0
  length : Near G R (t^2) 0
  gap : Near G R A A₀
  torque : Near G R y y₀
  cross : Near G R i i₀
  low : Near G R o o₀

structure First (B n A₀ y₀ i₀ f₀ q₀ : E) : Prop where
  slope : 2*f₀= -(y₀+B*A₀)
  drift : -B*q₀=n*y₀-2*i₀

lemma quotient [CharZero E] (p : Near G R x a) (v : Near G R y b)
    (h : a≠0) (q : x*z=y) (k : a*c=b) : Near G R z c := by
  have l:=v.div p h
  rw [←q,←k,mul_div_cancel_left₀ _ (p.value.ne h),mul_div_cancel_left₀ _ h] at l
  exact l

lemma surface (p : Near G R x a) (v : Near G R y b) (l : Near G R S 0) :
    Near G R (x+S*y) a := by
  simpa only [zero_mul,add_zero] using p.add (l.mul v)

variable (w₁ : Start G H t R B S n A y i o A₀ y₀ i₀ o₀)
include w₁

lemma Start.combined : Near G R (-B+S*y) (-B) :=
  surface (Near.const G R w₁.base).neg w₁.torque w₁.scale

lemma Start.diagonal : Near G R (1+S*A) 1 :=
  surface (Near.one G R) w₁.gap w₁.scale

lemma Start.second : Near G R (-1+S*o) (-1) :=
  surface (Near.one G R).neg w₁.low w₁.scale

end
end Three.RightStart
