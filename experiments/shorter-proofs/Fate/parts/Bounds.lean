/-! ## Bounded internal motion contributes bounded angular momentum -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Binary.Path
variable {P : Path} {t : ℝ}

lemma Around.regular (h : P.Around t) (hx : P.X t ≠ 0) : P.Ordinary t := by
  obtain ⟨_,h⟩ := h
  have w := h.regular hx
  exact ⟨w.first,w.second,w.third,w.x,w.y,w.inner,w.outer,w.energy⟩

lemma Ordinary.kinetic (o : P.Ordinary t) :
    P.μ*‖P.v t‖^2 + P.ν*‖P.w t‖^2 =
      2 * (P.e + (P.μ*P.k*(P.r t)⁻¹ + P.U t)) := by
  rw [o.energy,h]
  have hm := P.μ_pos
  field_simp
  ring

lemma Close.internal (h : P.Close) :
    ∃ C, ∀ᶠ t in atTop, P.r t ^ 2 * ‖P.v t‖^2 ≤ C := by
  obtain ⟨b,hb,bound⟩ := h.tight
  have hm := P.μ_pos
  have hk := P.k_pos
  have hn := P.ν_pos
  refine ⟨(2*(|P.e|+1)*b^2 + 2*P.μ*P.k*b)/P.μ,?_⟩
  filter_upwards [bound,h.laws,h.distant.eventually (gt_mem_nhds zero_lt_one)] with t hr h₁ h₂
  have hz : 0 ≤ P.r t := norm_nonneg _
  rw [le_div_iff₀ hm]
  by_cases he : P.X t = 0
  · rw [show P.r t = 0 by simp [r,he],zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_mul]
    positivity
  have o := h₁.regular he
  calc
    _ ≤ P.r t ^ 2 * (P.μ*‖P.v t‖^2 + P.ν*‖P.w t‖^2) := by
      nlinarith only [mul_nonneg (sq_nonneg (P.r t)) (mul_nonneg hn.le (sq_nonneg ‖P.w t‖))]
    _ = 2*(P.e+P.U t)*P.r t^2 + 2*P.μ*P.k*P.r t := by
      rw [o.kinetic]
      have hp := o.pos
      field_simp
      ring
    _ ≤ _ := by
      apply add_le_add
      · exact mul_le_mul (by linarith only [h₂,le_abs_self P.e]) (pow_le_pow_left₀ hz hr 2)
          (sq_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left hr (by positivity)

lemma Close.radial_product (h : P.Close) : ∃ C, ∀ᶠ t in atTop, |P.H t| ≤ C := by
  obtain ⟨C,hC⟩ := h.internal
  refine ⟨Real.sqrt C,?_⟩
  filter_upwards [hC] with t ht
  refine (abs_real_inner_le_norm _ _).trans (Real.le_sqrt_of_sq_le ?_)
  rwa [mul_pow]

lemma Close.tangential (h : P.Close) :
    ∃ C, ∀ᶠ t in atTop, |P.sweep t| ≤ C := by
  obtain ⟨C,hC⟩ := h.internal
  obtain ⟨a,h₀⟩ := conserved 0 1 h.laws
  obtain ⟨b,h₁⟩ := conserved 1 2 h.laws
  obtain ⟨c,h₂⟩ := conserved 2 0 h.laws
  refine ⟨(2*(a^2+b^2+c^2)+2*P.μ^2*C)/P.ν^2,?_⟩
  filter_upwards [hC,h₀,h₁,h₂] with t ht ha hb hc
  have each (i j : Fin 3) :
      P.ν^2 * turn i j (P.Y t) (P.w t)^2 ≤
      2*P.spin i j t ^ 2 + 2*P.μ^2 * turn i j (P.X t) (P.v t)^2 := by
    unfold spin
    linear_combination sq_nonneg
      (2*P.μ * turn i j (P.X t) (P.v t) + P.ν * turn i j (P.Y t) (P.w t))
  have hi := turns (P.X t) (P.v t)
  have ho : _ = P.sweep t := turns (P.Y t) (P.w t)
  have pos : 0 ≤ P.sweep t := by rw [←ho]; positivity
  rw [abs_of_nonneg pos,le_div_iff₀ (sq_pos_of_pos P.ν_pos),←ha,←hb,←hc]
  unfold r at ht
  linear_combination each 0 1 + each 1 2 + each 2 0 - P.ν^2*ho +
    2*P.μ^2*hi + 2*P.μ^2*ht + 2*P.μ^2*sq_nonneg ⟪P.X t,P.v t⟫

end ThreeBody.Space.Binary.Path
end
end
