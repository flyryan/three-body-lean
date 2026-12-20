import ImpulseIntegralLine

/-! Differentiation of the normalized parallel and normal coordinates. -/
namespace Three.ImpulseIntegral
noncomputable section
open RealPhase Filter Topology ImpulseGeometry Set MeasureTheory
variable {q v : V ℝ} {σ a r : ℝ}

/-- Derivative of the distance along a nonsingular free line. -/
lemma radius (h : v≠0) (b : normal v q≠0) (hs : σ^2=1) (a : ℝ) :
    HasDerivAt (fun t => len (z q v σ t))
     ((a*(normal v q ⋆₃ normal v q) + (σ + k q v σ*a)*k q v σ*(v ⋆₃ v)) /
       len (z q v σ a)) a := by
  have ha := hasDerivAt_id' a
  have hs₁ := (ha.pow 2).mul_const (normal v q ⋆₃ normal v q)
  have hs₂ := (((ha.const_mul (k q v σ)).const_add σ).pow 2).mul_const (v ⋆₃ v)
  have hp : a^2*(normal v q ⋆₃ normal v q) + (σ+k q v σ*a)^2*(v ⋆₃ v) ≠ 0 := by
    rw [← dot_eq h]
    exact self_ne (z_ne h b hs a)
  simp only [len,dot_eq h]
  convert! ((hs₁.fun_add hs₂).sqrt hp) using 1
  norm_num
  ring

lemma radius_sq (h : v≠0) (q : V ℝ) (σ a : ℝ) :
    len (z q v σ a)^2 =
      a^2 * (normal v q ⋆₃ normal v q) + (σ + k q v σ*a)^2 * (v ⋆₃ v) := by
  rw [len, Real.sq_sqrt (RealPhase.sq_nonneg _), dot_eq h]

/-- Derivative numerators of the two ratios in the primitive. -/
lemma slope_id {U W L H K t : ℝ} (hl : L ≠ 0) (h : L^2=t^2*U+H^2*W)
    (e : H=σ+K*t) :
    (1*L-t*((t*U+H*K*W)/L))/L^2 = σ*H*W / L^3 ∧
    (K*1*L-H*((t*U+H*K*W)/L))/L^2 = -σ*t*U / L^3 := by
  subst H
  constructor
  · field_simp
    linear_combination h
  · field_simp
    linear_combination K*h

end
end Three.ImpulseIntegral
