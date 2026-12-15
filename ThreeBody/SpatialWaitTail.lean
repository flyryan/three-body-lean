module

public import ThreeBody.SpatialWaitAfter

/-! # The inverse-square probability of a later first visit -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Wait
open Variation Spacing Tube MeasureTheory
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
lemma offset_limit (g : Laws H c) (hz : 0 < z) :
    Tendsto (fun h : ℝ => (H.contact (Tube.cut z h)-H.tuned)/h^2)
      (𝓝[>] 0) (𝓝 (c/z^2)) := by
  have ht := (g.offset.comp (cut_top hz)).div ((cut_limit hz).pow 2) (by positivity)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  have hh' : 0 < (Tube.cut z h:ℝ)+1 := by positivity
  simp only [Pi.div_apply,Function.comp_apply]
  field_simp

lemma late_lower (g : Laws H c) (hz : 1 < z) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      (H.contact (Tube.cut z h)-H.tuned) - 3*c*h^3 ≤
        volume.real (late φ (Tube.cut z h) (level H c h)) := by
  filter_upwards [after_full g hz,self_mem_nhdsWithin] with h hi hh
  have hc := g.positive
  have hp : 0 < h := hh
  have he : Icc H.tuned (H.contact (Tube.cut z h)-3*c*h^3) ⊆
      late φ (Tube.cut z h) (level H c h) := by
    rintro k ⟨hl,hu⟩
    exact ⟨hi ⟨hl,hu.trans (sub_le_self _ (by positivity))⟩,not_before g hp hu⟩
  have hf : volume (late φ (Tube.cut z h) (level H c h)) ≠ ⊤ :=
    ne_top_of_le_ne_top (close_finite φ _) (measure_mono sdiff_subset)
  refine le_trans ?_ (measureReal_mono he hf)
  rw [Real.volume_real_Icc,sub_right_comm]
  exact le_max_left _ _

theorem late_limit (g : Laws H c) (hz : 1 < z) :
    Tendsto (fun h : ℝ => volume.real (late φ (Tube.cut z h) (level H c h))/h^2)
      (𝓝[>] 0) (𝓝 (c/z^2)) := by
  have ht := offset_limit g (zero_lt_one.trans hz)
  have hd : Tendsto (fun h : ℝ => 3*c*h^3/h^2) (𝓝[>] 0) (𝓝 0) := by
    have hh := hsmall.const_mul (3*c)
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hp
    have he : 0 < h := hp
    field_simp
  have hl := ht.sub hd
  have hu := ht.add (hd.const_mul 2)
  rw [sub_zero] at hl
  rw [mul_zero,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [late_lower g hz] with h hh
    rw [←sub_div]
    exact div_le_div_of_nonneg_right hh (sq_nonneg _)
  filter_upwards [small_enough H c,self_mem_nhdsWithin] with h hm hp
  have he : 0 < h := hp
  have hc := g.positive
  have hf := measureReal_mono (μ:=volume) (after_in g he hm (Tube.cut z h)) measure_Icc_lt_top.ne
  rw [tail_length H _ (by positivity)] at hf
  rw [←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right hf (sq_nonneg _)

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space
