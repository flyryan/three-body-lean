import PoleFlatRead

/-! Every compatible plane admits low energy inner data with both angular vectors nonzero. -/
namespace Three.PoleFlat
noncomputable section
open Filter Topology PoleClock PoleEllipse PoleChart
open RealPhase.Data
variable {p : Site} {z : State} {w : Space} {l x : V ℝ}
namespace Pair
variable (a : Pair l) (p : Site)


theorem oppose {b : V ℝ} (k : b ≠ 0) :
    ∃ s : ℝ, s^2 = 1 ∧ p.L - s • b ≠ 0 := by
  by_cases h : p.L - (1:ℝ) • b = 0
  · rw [one_smul,sub_eq_zero] at h
    refine ⟨-1,by norm_num,?_⟩
    rw [h,neg_smul,one_smul,sub_neg_eq_add,←two_smul ℝ]
    exact smul_ne_zero two_ne_zero k
  exact ⟨1,one_pow _,h⟩

theorem start (k : PlaneGap.compatible l p.L) :
    ∃ b, a.decode p b ∈ p.O ∧ a.spin p b ≠ 0 := by
  obtain ⟨r,t,u,v⟩ := p.low_radius
  obtain ⟨s,y,n⟩ := oppose p (smul_ne_zero p.μ_pos.ne' (smul_ne_zero t.ne' a.independent))
  let b : Six := ![r,0,0,s,1,0]
  have x : (a.decode p b).1 = r • a.i := by simp [decode,base,add,b]
  have w : (a.decode p b).2.1 = s • a.j := by simp [decode,base,add,b]
  have j : biv (a.decode p b) = s • (r • (a.i ×₃ a.j)) := by
    rw [biv,x,w,cross_scaled,scaled_cross]
  have c : a.spin p b ≠ 0 := by
    change p.L - p.μ • biv (a.decode p b) ≠ 0
    rw [j, smul_comm p.μ s]
    exact n
  have e : p.e (a.decode p b) = p.μ*(1/2 - p.κ/r) := by
    rw [Site.e,PoleEllipse.energy,specific,x,w,len,mul_dot,dot_mul,mul_dot,dot_mul,
      a.ii,a.jj,mul_one,mul_one,←sq,←sq,Real.sqrt_sq t.le,y]
  have m : s ≠ 0 := fun d => by rw [d] at y;norm_num at y
  refine ⟨b,⟨?_,?_,e.trans_lt u,e.trans_lt v⟩,c⟩
  · rw [j]
    exact smul_ne_zero m (smul_ne_zero t.ne' a.independent)
  · rw [a.leg p k c]
    simpa [want,b,add] using a.i_ne

end Pair

end
end Three.PoleFlat
