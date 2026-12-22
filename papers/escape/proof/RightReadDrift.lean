import RightReadMarks

/-! Leading coefficients of the differential system. -/
namespace Three.RightRead
noncomputable section
open Three RatioLocal RightNear RightRows RightSheet RightFactor RightDrift RightStart 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E} {G₁ C₁ L₁ Y₁ B₁ D₁ f₁ q₁ K₀ L₀ A₀ C₀ B₀ D₀ i₀ j₀ k₀ l₀ m₀ p₀ l m : E} {A₁ f₀ q₀ y₀ o₀ u₁ v₁ u₂ v₂ : E} {j₁ k₁ l₁ m₁ p₁ : E} {C₂ C₃ C₄ : SpaceRows.Row E}


structure Lead (G : Clock D s) (R α β γ θ K₀ L₀ : E) : Prop where
  alpha : Near G R α (-2)
  beta : Near G R β (-1)
  gamma : Near G R γ 1
  theta : Near G R θ (-2)
  high : Near G R K₀ (-1)
  low : Near G R L₀ (-1)

structure Next (G : Clock D s) (R i j k l m p i₀ j₀ k₀ l₀ m₀ p₀ : E) : Prop where
  first : Near G R i i₀
  second : Near G R j j₀
  third : Near G R k k₀
  fourth : Near G R l l₀
  fifth : Near G R m m₀
  sixth : Near G R p p₀

variable [CharZero E] (u₀ : Feed H t a b e d B S n A y i o)
  (w₁ : Start G H t R B S n A y i o A₀ y₀ i₀ o₀)
include w₁

variable (v₀ : Parts H a d B S n A y i C f₁ q₁ u q)
  (w₂ : First B n A₀ y₀ i₀ f₀ q₀)
include v₀

include u₀ w₂

lemma ends : Near G R (d-a+2*C*(t^2*u)) (-1) ∧
    Near G R (3*a+d-H (a-d)+2*C*(t^2*u*q)) (-1) := by
  have tw : Near G R 2 2:=by simpa using Near.nat G R 2
  have th : Near G R 3 3:=by simpa using Near.nat G R 3
  have r : Near G R (a-d) 1 := u₀.gap.symm ▸ w₁.diagonal
  have l : Near G R d (-1) := u₀.low.symm ▸ w₁.second
  have m : Near G R a 0 := by simpa using r.add l
  have ⟨j,k⟩ := coefs u₀ w₁ v₀ w₂
  have e:=tw.mul (RightStart.torque w₁ v₀)
  constructor
  · simpa using (l.sub m).add (e.mul j)
  simpa using (((th.mul m).add l).sub (r.diff w₁.step)).add (e.mul k)

variable (w₀ : Corrections H n y i f₁ q₁ u q A₁ C₁ D₁)
  (w₃ : Marks B n y₀ i₀ f₀ q₀ u₁ C₀ D₀)
include w₀ w₃

theorem read : Lead G R (-2+S*A₁) (-q) (1+S*C₁) (-2+S*D₁)
    (d-a+2*C*(t^2*u)) (3*a+d-H (a-d)+2*C*(t^2*u*q)) := by
  have tw : Near G R 2 2:=by simpa using Near.nat G R 2
  have ⟨j,k⟩ := ends u₀ w₁ v₀ w₂
  exact ⟨RightStart.surface tw.neg (leading u₀ w₁ v₀ w₂ w₀ w₃) w₁.scale,
    (RightStart.drift w₁ v₀ w₂).neg,
    RightStart.surface (Near.one G R) (weight u₀ w₁ v₀ w₂ w₀ w₃) w₁.scale,
    RightStart.surface tw.neg (last u₀ w₁ v₀ w₂ w₀ w₃) w₁.scale,j,k⟩

end
end Three.RightRead
