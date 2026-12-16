module

public import ThreeBody.ReadingProducts
public import ThreeBody.ReadingOmissions

/-! # Recovery for the tabulated quadratic map with no derivative assumption -/
@[expose] public section
noncomputable section
namespace ThreeBody.Recovery.Stored

variable {D : ℤ}

lemma errors_pos (j : Slot) :
    0 ≤ val readings.e₁ j ∧ 0 ≤ val readings.e₂ j ∧ 0 ≤ val readings.tail j := by
  have he : ∀ j : Slot, 0 ≤ entry readings.e₁ j 0 ∧ 0 ≤ entry readings.e₂ j 0 ∧
      0 ≤ entry readings.tail j 0 := by decide +kernel
  unfold val
  exact_mod_cast he j

lemma error_nonneg (hD : 0 < D) (j : Slot) : 0 ≤ error readings D j := by
  obtain ⟨a,b,c⟩ := errors_pos j
  unfold error
  positivity

lemma slope_value (d : Data) (p : Assignment) (x v : State) (j : Slot) :
    (scale:ℝ) * slope d p x v j =
      action d.linear v j + action d.quad (productChange p x v) j := by
  simp only [slope,smul_apply,add_apply,ContinuousLinearMap.comp_apply,
    Pi.smul_apply,Pi.add_apply,smul_eq_mul,transform_apply]
  rw [←mul_assoc,mul_inv_cancel₀ scale_pos.ne',one_mul]

theorem exact_model (hD : 0 < D) (p : Assignment) (c : Report) :
    Model readings D (response readings p c) := by
  intro x hx
  have h := response_derivative readings p c x
  refine ⟨h.differentiableAt,fun v => ?_⟩
  rw [h.fderiv]
  refine ⟨productChange p x v,fun k => ?_,fun j => ?_⟩
  · simpa only [←mul_div_assoc,mul_one] using products_bound hx p v k
  rw [slope_value,add_sub_cancel_left,sub_self,abs_zero]
  exact mul_nonneg (error_nonneg hD j) (norm_nonneg _)

/-- Both radii, with an arbitrary fixed assignment of the product terms. -/
theorem table (p : Assignment) (c : Report) :
    AllSelections (response readings p c) (1/2^25) 71000 ∧
    AllSelections (response readings p c) (1/2^24) 200000 :=
  ⟨all_small (exact_model (by decide) p c),all_large (exact_model (by decide) p c)⟩

theorem one_bad (p : Assignment) (c : Report) {ε : ℝ} (he : 0 ≤ ε) {x z : State}
    (hx : x ∈ domain (1/2^25)) (hz : z ∈ domain (1/2^25)) {Y : Report}
    (ha : compatible (response readings p c x) Y 1 ε)
    (hb : compatible (response readings p c z) Y 1 ε) :
    ‖x-z‖ ≤ 142000 * ε :=
  robust (exact_model (by decide) p c) he hx hz ha hb

end ThreeBody.Recovery.Stored
