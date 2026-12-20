import PoleChartStationary

/-! The leading speed has zero derivative along the inner Kepler field. -/
namespace Three.PoleChart
noncomputable section
open Filter Topology PoleClock PoleEllipse
namespace Site


variable {p : Site} {z : State}

lemma energy_rate {x v : V ℝ} (κ : ℝ) (n : x ≠ 0) :
    HasDerivAt (fun t : ℝ =>
      specific κ (x+t • v) (v+t • ((-κ / len x^3) • x))) 0 0 := by
  let y := (-κ / len x^3) • x
  have l := len_rate (affine x v) (by simpa)
  have h := ((dot_rate (affine v y) (affine v y)).div_const 2).sub
    ((hasDerivAt_const (0:ℝ) κ).div l (by simpa using (length_pos n).ne'))
  rw [zero_smul,add_zero,zero_smul,add_zero] at h
  convert! h using 1
  simp only [y,mul_dot,dot_mul,dot_comm v x]
  have h0 := (length_pos n).ne'
  field_simp
  ring

lemma free_angle (p : Site) (z : State) :
    HasDerivAt (fun t : ℝ => p.C (z+t • K p.κ z)) 0 0 := by
  have h := cross_rate (affine z.1 z.2.1)
    (affine z.2.1 ((-p.κ / len z.1^3) • z.1))
  rw [zero_smul,add_zero,zero_smul,add_zero,cross_self,cross_scaled,cross_self,smul_zero,zero_add] at h
  have q := (h.const_smul p.μ).const_sub p.L
  rw [smul_zero,neg_zero] at q
  exact q

theorem fixed (k : z ∈ p.O) : slope (K p.κ) p.ρ z = 0 := by
  apply stationary k
  · have h := (energy_rate (v:=z.2.1) p.κ (valid k)).const_mul p.μ
    rw [mul_zero] at h
    exact h
  · have h := cross_rate (p.free_angle z) (affine z.2.2 0)
    rw [zero_cross,cross_zero,zero_add] at h
    have q := dot_rate h h
    rw [zero_dot,dot_zero,zero_add] at q
    exact q

end Site

end
end Three.PoleChart
