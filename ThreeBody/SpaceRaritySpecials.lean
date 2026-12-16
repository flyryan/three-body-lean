module

public import ThreeBody.SpaceRarityGraph

/-! # Sign constraints for a moving exceptional contact -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator Narrow
variable {k r t : ℝ} {M : Masses}

lemma cost_eq (hk : 1<k) (hr : 0<r) (h : Room k r t) :
    cost (meanSq k r t) (quotient k r t) t (k*t) =
      turnCoeff k r t*(P7 (meanSq k r t) (quotient k r t) t (k*t))^2 := by
  have hp := last_pos hk hr h
  simp only [cost,turnCoeff,form,slopeCoeff]
  field_simp
  ring

lemma cost_sign (hk : 1<k) (hr : 0<r) (h : Room k r t) (j : Mobile k r t) :
    cost (meanSq k r t) (quotient k r t) t (k*t) *
      P8 (meanSq k r t) (quotient k r t) t (k*t) ≤ 0 := by
  have hg : turnCoeff k r t * Locator.residual k r t < 0 := by
    have he := j.positive
    rw [Locator.demand,div_pos_iff] at he
    rcases he with ⟨u,v⟩|⟨u,v⟩
    · exact mul_neg_of_pos_of_neg v (neg_pos.mp u)
    exact mul_neg_of_neg_of_pos v (neg_neg_iff_pos.mp u)
  rw [cost_eq hk hr h,mul_right_comm]
  exact mul_nonpos_of_nonpos_of_nonneg hg.le (sq_nonneg _)

lemma special (hk : 1<k) (hr : 0<r) (h : Room k r t)
    (j : Locator.residual k r t=0 ∨ Mobile k r t) :
    Special (meanSq k r t) (quotient k r t) t (k*t) := by
  obtain ⟨ha,hb,hc⟩ := in_box hk hr h
  refine ⟨point hk hr h,h.time,ha,hb,hc,?_,?_⟩
  · have hp := h.motion
    unfold pace at hp
    linarith only [hp]
  rcases j with j|j
  · exact .inl j
  exact .inr ⟨j.align,cost_sign hk hr h j⟩

lemma rising (p : price M 19) :
    let A := heaviest M
    1<curvature A ∧ ∃ t, Room (curvature A) (offset A) t ∧
      Mobile (curvature A) (offset A) t := by
  obtain ⟨ha,hb⟩ := heaviest_first M
  have hl := (reorder M 18).not.mpr ((p 18).not.mpr (by decide))
  have hu : Suffices (heaviest M) 19 := (reorder M 19).mpr ((p 19).mpr le_rfl)
  rw [first_mass ha hb (by decide) (by decide),not_not,moving_iff] at hl
  rw [first_mass ha hb (by decide) (by decide),last_iff] at hu
  obtain ⟨hk,t,h,he|he⟩ := hl
  · exact (hu ⟨hk,t,h,he⟩).elim
  exact ⟨hk,t,h,he⟩

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
