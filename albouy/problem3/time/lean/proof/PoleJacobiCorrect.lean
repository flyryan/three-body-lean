import PoleJacobiForce

/-! A correction with zero first variation for the auxiliary coordinate. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse


/-- Adjust a tentative preimage to solve q × N = d whenever q ⊥ d. -/
def fix (q d n : V ℝ) :=
  n + (q ⋆₃ q)⁻¹ • ((d - q ×₃ n) ×₃ q)

lemma fix_idle {q d n : V ℝ} (a : d = q ×₃ n) : fix q d n = n := by
  rw [fix,a,sub_self,zero_cross,smul_zero,add_zero]

lemma fix_exact {q d n : V ℝ} (a : q ≠ 0) (b : q ⋆₃ d = 0) :
    q ×₃ fix q d n = d := by
  have e : q ⋆₃ (d - q ×₃ n) = 0 := by
    rw [dot_sub,b,dot_comm q (q ×₃ n),cross_dot_l,sub_zero]
  rw [fix,cross_sum,cross_scaled,double_cross,e,zero_smul,sub_zero,
    inv_smul_smul₀ (sq_positive a).ne',add_sub_cancel]

lemma fix_rate {q d n : ℝ → V ℝ} {u v : V ℝ}
    (a : HasDerivAt q u 0) (b : HasDerivAt n v 0)
    (e : HasDerivAt d (u ×₃ n 0 + q 0 ×₃ v) 0)
    (h : q 0 ≠ 0) (j : d 0 = q 0 ×₃ n 0) :
    HasDerivAt (fun t => fix (q t) (d t) (n t)) v 0 := by
  have r := e.fun_sub (cross_rate a b)
  rw [sub_self] at r
  have s := cross_rate r a
  rw [j,sub_self,zero_cross,zero_cross,zero_add] at s
  have t := b.add (((dot_rate a a).inv (sq_positive h).ne').smul s)
  simp only [j,sub_self,zero_cross,smul_zero,add_zero] at t
  exact t

end
end Three.PoleChart.Site
