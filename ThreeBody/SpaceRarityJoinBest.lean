module

public import ThreeBody.SpaceRarityJoinStation
public import ThreeBody.SpaceRarityOptimal

/-! # Exact optimizer from a support point of the two constraints -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open Rarity.Opt Rarity.Arc

variable {r w t d s u v k q x : ℝ}

/-- A feasible stationary point dominates every feasible site at least as high,
with equality only if both coordinates agree. -/
theorem Stationary.compare (h : Stationary r w t d) (j : Opt.Site s u v) (hs : r≤s) :
    s=r ∧ u=t ∧ v=d := by
  obtain ⟨hr,hw,ht⟩ := h.point.ranges
  obtain ⟨m,hm,hn,hx,hy⟩ := h.balance
  have h₀ : total m r w t d=0 := by simp [total,h.eq,h.active]
  have hb := Opt.bend hr hw ht j.region hm
  rw [hx,hy,h₀] at hb
  have hc := Opt.decreasing hr j.mass hw j.region hm hn hs
  have hv := j.reward hw hm
  exact ⟨by linarith only [hs,hb,hc,hv,sq_nonneg (u-t),sq_nonneg (v-d)],
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith only [hs,hb,hc,hv,sq_nonneg (u-t),sq_nonneg (v-d)])),
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith only [hs,hb,hc,hv,sq_nonneg (u-t),sq_nonneg (v-d)]))⟩

theorem Stationary.best (h : Stationary r w t d) (b : Best k) :
    summit k=r ∧ k=d/t := by
  obtain ⟨y,hj⟩ := best_site b
  obtain ⟨he,hu,hv⟩ := h.compare hj (h.site.limit b)
  rw [hu] at hv
  exact ⟨he, (eq_div_iff h.site.region.pos.ne').mpr hv⟩

theorem Stationary.optimum (h : Stationary r w t d) (p : Optimal q x) :
    11/q=r ∧ x=toShare (d/t) := by
  obtain ⟨j,b⟩ := Arc.best
  obtain ⟨rfl,rfl⟩ := p.unique b.optimal
  obtain ⟨he,hj⟩ := h.best b
  refine ⟨?_,congrArg toShare hj⟩
  rw [onset, div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ (by norm_num : (11:ℝ)≠0), he]

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
