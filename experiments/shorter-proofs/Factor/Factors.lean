import ThreeBody.SpaceFlyoutCoulombImpactSeriesBalance

namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries

/-- Factor the two equal products as the row and column products of a 2 × 3
array. The zero cases matter here, since the coefficient formulas are stated
for every balanced input, before imposing the physical inequalities. -/
theorem Balanced.factors {m : Constants} {I Λ : ℝ} (h : Balanced m I Λ) :
    ∃ s t u x y z : ℝ,
      I = s*x ∧ m.g = t*y ∧ m.mix = u*z ∧ Λ = s*t*u ∧ m.pressure = x*y*z := by
  have square (a b c d : ℝ) (e : a*b = c*d) :
      ∃ s t x y : ℝ, a = s*x ∧ b = t*y ∧ c = s*t ∧ d = x*y := by
    by_cases hc : c = 0
    · rw [hc, zero_mul] at e
      rcases mul_eq_zero.mp e with ha | hb
      · exact ⟨0,b,d,1,by simp [ha,hc]⟩
      · exact ⟨a,0,1,d,by simp [hb,hc]⟩
    refine ⟨c,1,a/c,b,(mul_div_cancel₀ a hc).symm,(one_mul b).symm,(mul_one c).symm,?_⟩
    rw [div_mul_eq_mul_div, e, mul_div_cancel_left₀ _ hc]
  obtain ⟨a,u,b,z,hab,hr,hΛ,hp⟩ := square (I*m.g) m.mix Λ m.pressure h
  obtain ⟨s,t,x,y,hI,hg,rfl,rfl⟩ := square I m.g a b hab
  exact ⟨s,t,u,x,y,z,hI,hg,hr,hΛ,hp⟩

end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries
