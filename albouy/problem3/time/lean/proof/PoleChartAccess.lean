import PoleChartBoundary

/-! A chart point with invertible normal coordinates for every joint level. -/
namespace Three.PoleChart
noncomputable section
open Filter Topology PoleClock PoleEllipse
namespace Site
variable (p : Site)


def test (r v : ℝ) : State := (![r,0,0],![0,v,0],![1,0,0])

lemma low_radius : ∃ r : ℝ, 0 < r ∧ p.μ*(1/2 - p.κ/r) < 0 ∧ p.μ*(1/2 - p.κ/r) < p.h := by
  have h := p.μ_pos
  have u := p.κ_pos
  refine ⟨p.κ/(2+|p.h|/p.μ),by positivity,?_⟩
  rw [div_div_cancel₀ u.ne']
  have e : p.μ*(1/2 - (2+|p.h|/p.μ)) = -3*p.μ/2-|p.h| := by field_simp;ring
  rw [e]
  constructor <;> linarith [neg_abs_le p.h,abs_nonneg p.h]

theorem access : ∃ z ∈ p.O, p.C z 2 ≠ 0 ∧ z.2.2 2 = 0 := by
  obtain ⟨r,t,b,c⟩ := p.low_radius
  have j := mul_pos p.μ_pos t
  obtain ⟨v,vv,n⟩ : ∃ v : ℝ, v^2 = 1 ∧ p.L 2 - p.μ*(r*v) ≠ 0 := by
    by_cases h : p.L 2 - p.μ*(r*1) = 0
    · refine ⟨-1,by norm_num,?_⟩
      linarith
    · exact ⟨1,by norm_num,h⟩
  have w : v ≠ 0 := fun d => by rw [d] at vv;norm_num at vv
  have k : p.C (test r v) 2 ≠ 0 := by simpa [test,C,biv,cross] using n
  have q : p.e (test r v) = p.μ*(1/2 - p.κ/r) := by
    simp [e,energy,specific,test,len,dot3,←sq,vv,Real.sqrt_sq t.le]
  refine ⟨test r v,⟨?_,?_,q.trans_lt b,q.trans_lt c⟩,k,rfl⟩
  · intro a
    have f := congrFun a 2
    simp [biv,cross,test,t.ne',w] at f
  · intro a
    have f := congrFun a 1
    change (p.C (test r v)) 2 * 1 - p.C (test r v) 0 * 0 = 0 at f
    exact k (by simpa using f)

end Site

end
end Three.PoleChart
