module

public import ThreeBody.SpatialGaloisCandidate
public import ThreeBody.SpatialGaloisSecant

/-! # The candidate has exactly one root between 0.94 and 0.9401 -/
@[expose] public section
noncomputable section
open Polynomial
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Mod71
open Place.Strip

open Critical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
lemma slope_positive : 0<(floors 9400 9401 10000 Critical.P).2 := by decide +kernel

lemma widen {x : ℝ} (h : Contains lower upper denom x) :
    Contains 9400 9401 10000 x := by
  obtain ⟨_,hx,ha,hb⟩ := h
  refine ⟨by decide,hx,?_,?_⟩
  · norm_num [lower,denom] at ha ⊢
    linarith only [ha]
  norm_num [upper,lower,denom] at hb ⊢
  linarith only [hb]

theorem unique_root : ∃! x : ℝ, Contains 9400 9401 10000 x ∧
    Place.Strip.evaluate x Critical.P=0 := by
  obtain ⟨r,h,hr⟩ := root
  exact ⟨r,⟨widen h,hr⟩,fun _ hx => secant_unique slope_positive hx.1 (widen h) hx.2 hr⟩

theorem root_location {x : ℝ} (hx : Contains 9400 9401 10000 x)
    (he : Place.Strip.evaluate x Critical.P=0) : Contains lower upper denom x := by
  obtain ⟨r,h,hr⟩ := root
  exact (secant_unique slope_positive hx (widen h) he hr).symm ▸ h

end Mod71
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
