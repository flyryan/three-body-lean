module

public import ThreeBody.SpaceRarityOrigin

/-! # At most 44 or 66 exceptional projected values -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Polynomial Turning Locator
variable {k t r : ℝ}

/-- With the split fixed, both conditions project to equations for
the reciprocal of the positive time parameter. -/
theorem sweep_limit (hk : 1<k) :
    Limits (fun x => ∃ r t, x=t⁻¹ ∧ 0<r ∧ Room k r t ∧ minor k r t=0) 44 := by
  refine Limits.of_roots (sweep_regular hk)
    (projection_degree (primary_size k).total (sweep_size k).total 4 2) ?_
  rintro _ ⟨r,t,rfl,hr,h,hm⟩
  have hk₀ := zero_lt_one.trans hk
  have hd := (Locator.det_pos h.time h.early hk₀).ne'
  have he := (root_iff hr).mp (h.root hk₀ hr)
  have hf := norm_eq k t⁻¹ t r 1
  have hg := moving_eq t⁻¹ r 1 hd
  rw [inv_mul_cancel₀ h.time.ne',mul_one,he,mul_zero] at hf
  rw [inv_mul_cancel₀ h.time.ne',mul_one,hm,mul_zero] at hg
  apply detected (natDegree_map_le.trans (primary_size k).single)
    (natDegree_map_le.trans (sweep_size k).single) (by decide) (y:=t⁻¹*r)
  · rwa [primary_eval]
  rwa [sweep_eval]

theorem steady_limit (hk : 1<k) :
    Limits (fun x => ∃ r t, x=t⁻¹ ∧ 0<r ∧ Room k r t ∧ Locator.residual k r t=0) 66 := by
  refine Limits.of_roots (steady_regular hk)
    (projection_degree (primary_size k).total (steady_size k).total 4 3) ?_
  rintro _ ⟨r,t,rfl,hr,h,hm⟩
  have hk₀ := zero_lt_one.trans hk
  have hd := (Locator.det_pos h.time h.early hk₀).ne'
  have he := (root_iff hr).mp (h.root hk₀ hr)
  have hf := norm_eq k t⁻¹ t r 1
  have hg := quiet_eq t⁻¹ r 1 hd
  rw [inv_mul_cancel₀ h.time.ne',mul_one,he,mul_zero] at hf
  rw [inv_mul_cancel₀ h.time.ne',mul_one,hm,mul_zero] at hg
  apply detected (natDegree_map_le.trans (primary_size k).single)
    (natDegree_map_le.trans (steady_size k).single) (by decide) (y:=t⁻¹*r)
  · rwa [primary_eval]
  rwa [steady_eval]

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
