import RightMinusForces

/-! First-order bounds for the torque at the negative formal intercept. -/
namespace Three.RightMinus
noncomputable section
open Three RatioLocal RightNear RightRows RightSheet RightFactor RightDrift RightStart RightRead RightFit 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E} {G₁ C₁ L₁ Y₁ B₁ D₁ f₁ q₁ K₀ L₀ A₀ C₀ B₀ D₀ i₀ j₀ k₀ l₀ m₀ p₀ l m : E} {A₁ f₀ q₀ y₀ o₀ u₁ v₁ u₂ v₂ : E} {j₁ k₁ l₁ m₁ p₁ : E} {C₂ C₃ C₄ : SpaceRows.Row E}
variable [CharZero E]


variable (v₀ : RightSheet.Chart G H t (-z)) (b₁ : H B=0) (d₁ : H h=0)
  (c₁ : H c=0) (b₀ : B≠0) (c₀ : c≠0)
include v₀

include b₁ d₁ c₁ c₀ b₀ in
theorem start : Start G H t t B (t*c) 1 (diag t z B h c) (sum t z B c) (off z B)
    (bottom t z h c) 0 (-B) (-B) 0 := by
  have r : Near G t z (-1) := by simpa only [neg_neg] using v₀.linear.neg
  have u:=Near.one G t
  have m:=Near.const G t (v₀.same d₁)
  have w:=Near.const G t (v₀.same b₁)
  have v:=Near.const G t (v₀.same c₁)
  have tw : Near G t 2 2:=by simpa using Near.nat G t 2
  have p:=w.div (r.pow 3) (by norm_num)
  have l : Near G t (t^2) 0 := by rw [pow_two];exact v₀.first.cut v₀.basic.1
  have j : Near G t (t^2/c) 0:=by simpa only [zero_div] using l.div v c₀
  have e : Near G t (off z B) (-B) := by
    have f:=(w.div tw (by norm_num)).mul ((u.div (r.pow 3) (by norm_num)).sub u)
    rw [show B/2*(1/(-1)^3-1)= -B by ring] at f
    exact f
  refine ⟨v₀.first,w.fixed,b₀,u.fixed,v₀.first.cut v.value,l,?_,?_,e,?_⟩
  · have f:=((((u.sub w).add m).add p).neg).add (m.div (r.pow 3) (by norm_num))
    simpa only [diag,zero_mul] using j.mul f
  · simpa only [sum,zero_mul,add_zero] using e.add (j.mul p)
  simpa only [bottom,zero_mul] using j.mul (m.neg.div (r.pow 3) (by norm_num))

end
end Three.RightMinus
