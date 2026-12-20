import PoleEllipseEndpoints

/-! Every regular elliptic state supplies a seed. -/
namespace Three.PoleEllipse
noncomputable section
open Filter Topology


/-- The initial ellipse can have arbitrary orientation or eccentricity less than one.
    Neither an apsidal axis nor a choice of orbital plane coordinates is needed. -/
theorem choose {κ : ℝ} {x v : V ℝ} (g : 0 < κ) (j : x ×₃ v ≠ 0)
    (e : specific κ x v < 0) :
    ∃ (p : Seed) (w : ℝ), 0 < w ∧ p.x = x ∧ w • p.u = v ∧ w^2*p.a = κ := by
  have hx : x ≠ 0 := fun q => j (by rw [q,zero_cross])
  have r := length_pos hx
  let w := Real.sqrt (-2*specific κ x v)
  have hw : 0 < w := Real.sqrt_pos.2 (by linarith)
  have ew : w^2 = -2*specific κ x v := Real.sq_sqrt (by linarith)
  have s : w • (w⁻¹ • v) = v := smul_inv_smul₀ hw.ne' v
  have t : x ×₃ (w⁻¹ • v) ≠ 0 := by
    rw [cross_scaled]
    exact smul_ne_zero (inv_ne_zero hw.ne') j
  have h : (w⁻¹ • v) ⋆₃ (w⁻¹ • v) = 2*(κ/w^2)/len x - 1 := by
    rw [mul_dot,dot_mul]
    have eq : w^2*len x = -(v ⋆₃ v)*len x+2*κ := by
      rw [ew,specific]
      field_simp
      ring
    field_simp
    linarith
  refine ⟨⟨x,w⁻¹ • v,κ/w^2,len x,by positivity,r,len_sq x,h,t⟩,w,hw,rfl,s,?_⟩
  exact mul_div_cancel₀ κ (pow_ne_zero 2 hw.ne')

end
end Three.PoleEllipse
