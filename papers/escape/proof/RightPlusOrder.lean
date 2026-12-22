import RightPlusForces

/-! Obtain the estimates with a quadratic error term on the unit branch. -/
namespace Three.RightPlus
noncomputable section
open Three RatioLocal RightNear RightRows RightSheet RightFactor RightDrift RightStart RightRead RightFit 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E} {G₁ C₁ L₁ Y₁ B₁ D₁ f₁ q₁ K₀ L₀ A₀ C₀ B₀ D₀ i₀ j₀ k₀ l₀ m₀ p₀ l m : E} {A₁ f₀ q₀ y₀ o₀ u₁ v₁ u₂ v₂ : E} {j₁ k₁ l₁ m₁ p₁ : E} {C₂ C₃ C₄ : SpaceRows.Row E}
variable [CharZero E]


variable (v₀ : RightSheet.Chart G H t z) (b₁ : H B=0) (d₁ : H h=0)
  (b₀ : B≠0)
include v₀ d₁

lemma cross : Near G (t^2) (off z h) (-(3*h/2)) := by
  have r:=v₀.square
  have u:=Near.one G (t^2)
  have l:=Near.const G (t^2) (v₀.same d₁)
  have m:=(l.neg.mul (((r.pow 2).add r).add u)).div
    ((r.pow 3).mul (r.add u)) (by norm_num)
  rw [show -h*(1^2+1+1)/(1^3*(1+1))= -(3*h/2) by ring] at m
  exact m

include b₁ b₀ in
theorem start : Start G H t (t^2) B (t^3) 3 (diag z B h) (sum z B h) (off z h)
    (bottom z h) (-1) (B-3*h/2) (-(3*h/2)) (-h) := by
  have r:=v₀.square
  have u:=Near.one G (t^2)
  have m:=Near.const G (t^2) (v₀.same d₁)
  have w:=Near.const G (t^2) (v₀.same b₁)
  have p:=w.div (r.pow 3) (by norm_num)
  have c:=cross v₀ d₁
  refine ⟨v₀.second,w.fixed,b₀,?_,?_,?_,?_,?_,c,?_⟩
  · have a:Near G (t^2) 3 3:=by simpa using Near.nat G (t^2) 3
    exact a.fixed
  · rw [show t^3=t^2*t by ring]
    exact v₀.second.cut v₀.basic.1
  · simpa only [mul_one] using v₀.second.cut u.value
  · have f:=((((u.sub w).add m).add p).neg).add (m.div (r.pow 3) (by norm_num))
    rw [show -(1-B+h+B/1^3)+h/1^3= -1 by ring] at f
    exact f
  · have f:=c.add p
    rw [show -(3*h/2)+B/1^3=B-3*h/2 by ring] at f
    exact f
  simpa only [one_pow,div_one,bottom] using m.neg.div (r.pow 3) (by norm_num)

end
end Three.RightPlus
