import PoleJacobiShell

/-! The sign of one scalar velocity selects exactly one lift of the two constraints. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse
variable {p : Site} {w : Space}


lemma velocity_unique {n u v : V ℝ} (a : 0 < n ⋆₃ u) (b : 0 < n ⋆₃ v)
    (s : u ⋆₃ u = v ⋆₃ v) (j : n ×₃ u = n ×₃ v) : u = v := by
  have k := cross_sq n u
  rw [j,cross_sq,s] at k
  have t : n ⋆₃ u = n ⋆₃ v := by nlinarith
  have ne : n ≠ 0 := by intro nn; rw [nn,zero_dot] at a; exact lt_irrefl _ a
  have h := congrArg (fun x => n ×₃ x) j
  simp only [double_cross,t] at h
  exact smul_right_injective _ (sq_positive ne).ne' (sub_right_inj.mp h)

def joint (p : Site) (x y v u : V ℝ) : Prop :=
  p.amounts x y v u = p.h ∧ p.μ • (x ×₃ v) + p.ν • (y ×₃ u) = p.L

lemma Legal.unique (d : p.Legal w) {u : V ℝ}
    (j : p.joint w.2.1 (p.Y w) w.2.2.1 u) (h : 0 < p.n w.2 ⋆₃ u) :
    u = p.Vout w := by
  apply velocity_unique h d.dot
  · have a := j.1
    rw [d.sum] at a
    apply mul_left_cancel₀ p.ν_pos.ne'
    linarith [d.magnitude]
  · have a : p.ν • ((p.Y w) ×₃ u) = p.C w.2 := eq_sub_of_add_eq' j.2
    rw [←d.saved,Y,scaled_cross,scaled_cross] at a
    exact smul_right_injective _ (inv_ne_zero d.sign.ne') (smul_right_injective _ p.ν_pos.ne' a)

end
end Three.PoleChart.Site
