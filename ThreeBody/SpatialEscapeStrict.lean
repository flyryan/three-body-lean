module

public import ThreeBody.SpatialEscapeSeries

/-! # A strict increase before the inner pair reaches the length bound -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n i : ℕ}

open Flyout (left right left_pos right_pos outerMass outer_pos)
open Detection (rho innerRadius outerRadius positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)


lemma strict_field (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (hi : r < L) (hn : b*L < R) : field a b R r < field a b R L := by
  have aux (s : ℝ) (hs : s ∈ Icc r L) :=
    point_pos ha hb (hr.trans hs.1) ((mul_le_mul_of_nonneg_left hs.2 hb.le).trans_lt hn)
  have hd : ContinuousOn (field a b R) (Icc r L) := by
    intro s hs
    obtain ⟨h₁,h₂,_⟩ := aux s hs
    exact (field_stretch h₁ h₂).continuousAt.continuousWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Icc r L) hd _ (left_mem_Icc.mpr hi.le)
    (right_mem_Icc.mpr hi.le) hi
  intro s hs
  rw [interior_Icc] at hs
  obtain ⟨h₁,h₂,_⟩ := aux s (Ioo_subset_Icc_self hs)
  have hh := hr.trans_lt hs.1
  have hl := (sub_lt_self R (mul_pos hb hh)).trans (lt_add_of_pos_right R (mul_pos ha hh))
  rw [(field_stretch h₁ h₂).deriv]
  exact mul_pos (by positivity)
    (sub_pos.mpr (one_div_lt_one_div_of_lt (pow_pos h₁ 3) (pow_lt_pow_left₀ hl h₁.le (by decide))))

/-- If the pair is strictly inside the proposed bound, the maximum
adverse acceleration cannot occur. This includes a pair collision. -/
lemma strict_acceleration (hi : innerRadius (f t) < L) (ho : heavy M * L < rho M f t) :
    -(Detection.gravity M * strength M (rho M f t) L) < radialAccel M f t := by
  have hw : Band M (innerRadius (f t)) (f t) :=
    ⟨le_rfl,(mul_le_mul_of_nonneg_left hi.le (heavy_pos M).le).trans_lt ho⟩
  have hlt := strict_field (light_pos M) (heavy_pos M) (norm_nonneg _) hi ho
  exact (neg_lt_neg (mul_lt_mul_of_pos_left hlt (positive_gravity M))).trans_le hw.bound_acceleration

theorem score_rises (H : Flight M e D f) (ht : t ∈ D)
    (hi : innerRadius (f t) < L) (ho : heavy M * L < rho M f t) (hu : 0 < radialSpeed M f t) :
    ∀ᶠ s in 𝓝[>] t, score M L f t < score M L f s := by
  have hw : Band M L (f t) := ⟨hi.le,ho⟩
  have hh : HasDerivAt (score M L f)
      (2*radialSpeed M f t *
        (radialAccel M f t+Detection.gravity M*strength M (rho M f t) L)) t := by
    convert! ((hw.speed_rate H ht).pow 2).sub
      ((hw.work_motion (H.laws t ht)).const_mul (2*Detection.gravity M)) using 1
    norm_num
    ring
  have hp := mul_pos (mul_pos two_pos hu)
    (neg_lt_iff_pos_add.mp (strict_acceleration hi ho))
  filter_upwards [eventually_mem_nhdsWithin,
    (hh.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).eventually (lt_mem_nhds hp)] with s hs h
  rw [slope_def_field] at h
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hs)).mp h)

end Tidal.Endpoint

end ThreeBody.Space
