import RightReadFinal

/-! A prescribed approximation for every entry, with a common error scale. -/
namespace Three.RightFit
noncomputable section
open Three RatioLocal RightNear RightRows RightSheet RightFactor RightDrift RightStart RightRead
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E} {G₁ C₁ L₁ Y₁ B₁ D₁ f₁ q₁ K₀ L₀ A₀ C₀ B₀ D₀ i₀ j₀ k₀ l₀ m₀ p₀ l m : E} {A₁ f₀ q₀ y₀ o₀ u₁ v₁ u₂ v₂ : E} {j₁ k₁ l₁ m₁ p₁ : E} {C₂ C₃ C₄ : SpaceRows.Row E}


structure Fit (G : Clock D s) (R : E) (X Y : SpaceRows.Row E) : Prop where
  α : Near G R X.α Y.α
  β : Near G R X.β Y.β
  γ : Near G R X.γ Y.γ
  θ : Near G R X.θ Y.θ
  K : Near G R X.K Y.K
  L : Near G R X.L Y.L
  p₂ : Near G R X.p₂ Y.p₂
  p₁ : Near G R X.p₁ Y.p₁
  p₀ : Near G R X.p₀ Y.p₀
  q₁ : Near G R X.q₁ Y.q₁
  q₀ : Near G R X.q₀ Y.q₀
  t₁ : Near G R X.t₁ Y.t₁
  t₀ : Near G R X.t₀ Y.t₀

def values (n i j k l m p : E) : SpaceRows.Row E :=
  row (fun _=>0) (-2) (-1) 1 (-2) (-1) (-1) n i j k l m p

variable (r₁ : Lead G R α β γ θ K₀ L₀)
  (r₂ : Next G R i j k l m p i₀ j₀ k₀ l₀ m₀ p₀)
  (r₃ : Step G H R) (r₄ : D n=0)
include r₁ r₂ r₃ r₄

theorem fits : Fit G R (row H α β γ θ K₀ L₀ n i j k l m p)
    (values n i₀ j₀ k₀ l₀ m₀ p₀) := by
  have b : Near G R 2 2:=by simpa using Near.nat G R 2
  have c : Near G R 4 4:=by simpa using Near.nat G R 4
  have e:=r₂.first.sub (c.mul r₂.second)
  have h:=Near.const G R r₄
  refine ⟨r₁.alpha,r₁.beta,r₁.gamma,r₁.theta,r₁.high,r₁.low,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (c.mul r₂.second).sub (b.mul r₂.first)
  · exact ((((r₂.first.diff r₃).add (e.mul r₁.alpha)).add
      ((h.add b).mul r₂.first)).sub (b.mul r₂.fourth))
  · exact (((r₂.fourth.diff r₃).sub (c.mul r₂.second)).add (e.mul r₁.theta)).add
      ((h.add b).mul r₂.fourth)
  · exact r₂.first.sub (b.mul r₂.second)
  · exact (((r₂.second.diff r₃).add ((h.sub c).mul r₂.second)).add (e.mul r₁.beta)).add
      (b.mul r₂.fourth)
  · exact ((r₂.second.mul r₁.high).sub r₂.third).sub (b.mul r₂.fifth)
  · exact ((((r₂.third.diff r₃).add (e.mul r₁.gamma)).add (r₂.second.mul r₁.low)).add
      ((h.sub (Near.one G R)).mul r₂.third)).sub (b.mul r₂.sixth)

end
end Three.RightFit
