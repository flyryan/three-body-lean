module

public import ThreeBody.SpaceFlyoutCoulombVelocity

/-! # An integrable remainder from a quadratic time substitution -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
lemma sq_top : Tendsto (fun t : ℝ => t^2) atTop atTop :=
  tendsto_pow_atTop (by decide)

lemma sq_rate (v : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*v) v := by
  convert! (hasDerivAt_id' v).pow 2 using 1
  simp

lemma shortfall (H : Flight M e D f) (h : Outcome D f) (hx : Repeats f X)
    (hw : 0 < ‖W‖) (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W)) :
    Tendsto (fun v : ℝ => v⁻¹ • (jacobi M f (v^2)-v^2 • W)) atTop (𝓝 0) := by
  let Y := fun v : ℝ => (2*v) • (deriv (jacobi M f) (v^2)-W)
  have hd : ∀ᶠ v in atTop, HasDerivAt
      (fun s : ℝ => jacobi M f (s^2)-s^2 • W) (Y v) v := by
    filter_upwards [sq_top.eventually (motion H h)] with v hv
    dsimp only [Y]
    rw [smul_sub]
    exact (hv.1.scomp (h:=fun t : ℝ => t^2) v (sq_rate v)).sub ((sq_rate v).smul_const W)
  apply RadialPhase.limiting_ray hd
  have hy := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul 2).smul
    ((velocity H h hx hw hW).comp sq_top)
  rw [mul_zero,zero_smul] at hy
  apply hy.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
  dsimp only [Y,Function.comp_def]
  rw [smul_smul,show 2*v⁻¹*v^2=2*v by field_simp]

lemma sq_inner (hx : Repeats f X) :
    Tendsto (fun v : ℝ => v⁻¹ • pair (f (v^2))) atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := hx.bounded
  refine squeeze_zero_norm' (a:=fun v : ℝ => v⁻¹*b) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ),sq_top.eventually hb] with v hv he
    rw [norm_smul_of_nonneg (inv_pos.mpr hv).le]
    exact mul_le_mul_of_nonneg_left he (inv_pos.mpr hv).le
  simpa only [zero_mul] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).mul_const b

lemma sq_vectors (H : Flight M e D f) (h : Outcome D f) (hx : Repeats f X)
    (hw : 0 < ‖W‖) (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W)) :
    Tendsto (fun v : ℝ => v • (wing f (v^2)-(-W))) atTop (𝓝 0) ∧
    Tendsto (fun v : ℝ => v • (tip f (v^2)-(-W))) atTop (𝓝 0) := by
  have hh := (shortfall H h hx hw hW).neg.sub ((sq_inner hx).const_smul (Flyout.right M))
  rw [neg_zero,smul_zero,sub_zero] at hh
  have he : Tendsto (fun v : ℝ => v • (wing f (v^2)-(-W))) atTop (𝓝 0) := by
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
    unfold wing jacobi Flyout.offset
    rw [smul_sub v,smul_smul v, show v*(v^2)⁻¹=v⁻¹ by field_simp,
      smul_sub v⁻¹, smul_smul v⁻¹,show v⁻¹*v^2=v by field_simp]
    module
  refine ⟨he,?_⟩
  have hb := he.add (sq_inner hx)
  rw [add_zero] at hb
  apply hb.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
  unfold wing tip pair
  rw [smul_sub v,smul_smul,show v*(v^2)⁻¹=v⁻¹ by field_simp,smul_sub v,smul_smul,
    show v*(v^2)⁻¹=v⁻¹ by field_simp]
  module

end Tidal.LongRange

end ThreeBody.Space
