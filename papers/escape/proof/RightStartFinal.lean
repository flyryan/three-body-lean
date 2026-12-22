import RightStartSlope

/-! The rescaled factors have nonzero leading terms on both charts. -/
namespace Three.RightStart
noncomputable section
open Three RatioLocal RightNear RightRows RightSheet RightFactor RightDrift 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E} {G₁ C₁ L₁ Y₁ B₁ D₁ f₁ q₁ K₀ L₀ A₀ C₀ B₀ D₀ i₀ j₀ k₀ l₀ m₀ p₀ l m : E} {A₁ f₀ q₀ y₀ o₀ u₁ v₁ u₂ v₂ : E}


variable [CharZero E] (u₀ : Feed H t a b e d B S n A y i o)
  (w₁ : Start G H t R B S n A y i o A₀ y₀ i₀ o₀)
include w₁

variable (v₀ : Parts H a d B S n A y i C f₁ q₁ u q)
  (w₂ : First B n A₀ y₀ i₀ f₀ q₀)
include v₀

include w₂

include u₀ in
theorem radial : Near G R u (B/2) := by
  rw [v₀.radial]
  have j : Near G R 2 2 := by simpa using Near.nat G R 2
  exact surface ((Near.const G R w₁.base).div j (by norm_num)) (slope u₀ w₁ v₀ w₂) w₁.scale

theorem drift : Near G R q 1 := by
  rw [v₀.drift]
  exact surface (Near.one G R) (offset w₁ v₀ w₂) w₁.scale

include u₀ in
theorem coefs : Near G R (t^2*u) 0 ∧ Near G R (t^2*u*q) 0 := by
  have p : Near G R (t^2*u) 0 := by
    simpa only [zero_mul] using w₁.length.mul (radial u₀ w₁ v₀ w₂)
  exact ⟨p,by simpa only [zero_mul] using p.mul (drift w₁ v₀ w₂)⟩

end
end Three.RightStart
