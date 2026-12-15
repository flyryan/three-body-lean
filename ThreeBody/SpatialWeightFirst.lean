module

public import ThreeBody.SpatialWeightAtomless
public import ThreeBody.SpaceFlyoutStepsResult

/-! # A second sampling law controlled by the very first pass -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Weight
open Variation Spacing Tube Wait MeasureTheory
variable {k l b T s t δ ρ c a z h R ε C : ℝ} {φ w : ℝ → ℝ} {H : Curve φ} {E U : Set ℝ}
variable {μ : Measure ℝ} [IsFiniteMeasure μ]
open Tidal.Shooting.Steps

lemma positive_side (H : Curve φ) {u : ℝ} (hR : R ≤ 1)
    (hk : adjust H u ∈ close φ R) : adjust H u ∈ hit φ 0 R := by
  obtain ⟨i,hi⟩ := some_hit H hR hk
  obtain ⟨F⟩ := H.pull hk.1
  have hs : Slot H (adjust H u) 0 := by
    apply (slot_zero H).mpr
    exact ((interlace H 0).2.le.trans (le_add_of_nonneg_right (sq_nonneg u)))
  exact (iff_hit F).mpr (((at_date H F 0).mpr hs).2 _ (F.date_pos i).le |>.trans_lt
    ((iff_hit F).mp hi))

lemma fourth_power (hR : 0 < R) : (R^((1:ℝ)/4))^2 = √R := by
  rw [←Real.rpow_mul_natCast hR.le,Real.sqrt_eq_rpow]
  norm_num

lemma sampled_lower (H : Curve φ) (hR : 0 < R) (hs : R^((1:ℝ)/4) ≤ 1/50) :
    Icc 0 (R^((1:ℝ)/4)) ⊆ adjust H ⁻¹' close φ R ∩ source := by
  rintro u ⟨hu,hq⟩
  have hx : u ∈ source := ⟨hu,hq.trans hs⟩
  have hk := legal H hx
  obtain ⟨F⟩ := H.pull (abs_le.mpr hk)
  have hh := pow_le_pow_left₀ hu hq 2
  rw [fourth_power hR] at hh
  refine ⟨enter H (i:=0) ((iff_hit F).mpr ((H.pass F 0).2.trans_lt ?_)),hx⟩
  change 254/1000*(adjust H u-H.contact 0)^2 < R
  rw [adjust,add_sub_cancel_left]
  have he := pow_le_pow_left₀ (sq_nonneg u) hh 2
  rw [sq_sqrt hR.le] at he
  linarith

lemma sampled_upper (H : Curve φ) (hR : 0 < R) :
    adjust H ⁻¹' close φ R ∩ source ⊆ Icc 0 (2*R^((1:ℝ)/4)) := by
  rintro u ⟨hu,hq⟩
  have hx : H.margin (adjust H u) ≤ 3*√R := coarse H hR hu
  have ha : H.contact 0 ≤ adjust H u := le_add_of_nonneg_right (sq_nonneg u)
  rw [H.beyond ha,adjust,add_sub_cancel_left] at hx
  refine ⟨hq.1,?_⟩
  by_contra! h
  have hm := pow_le_pow_left₀ (show 0 ≤ 2*R^((1:ℝ)/4) by positivity) h.le 2
  rw [mul_pow,fourth_power hR] at hm
  linarith [Real.sqrt_pos.mpr hR]

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
