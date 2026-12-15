module

public import ThreeBody.SpaceFlyoutCoulombLogCoefficient

/-! # Logarithmic mass recovery from a single scalar trace -/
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
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Inertia
open Ejection.Cycle (masses)
open Forward (score)
variable {p : ℝ → ℝ} {q d₀ z₀ : ℝ}
open Detection (rho)

lemma exterior_log (h : Offset M f W B) :
    Tendsto (fun t => (log t)⁻¹ • (jacobi M f t - t • W)) atTop (𝓝 (shift M W • W)) := by
  unfold Offset at h
  have hl := (Real.tendsto_log_atTop.inv_tendsto_atTop.smul h).add_const (shift M W • W)
  rw [zero_smul,zero_add] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have hp := Real.log_pos ht
  rw [Pi.inv_apply,epoch,add_smul,←sub_sub,smul_sub,smul_smul,
    mul_left_comm,inv_mul_cancel₀ hp.ne',mul_one,sub_add_cancel]

lemma radial_log (h : Offset M f W B)
    (hi : Tendsto (fun t => t⁻¹ • jacobi M f t) atTop (𝓝 W)) :
    Tendsto (fun t => (rho M f t^2 - t^2*‖W‖^2)/(2*t*log t))
      atTop (𝓝 (shift M W * ‖W‖^2)) := by
  have hl := ((exterior_log h).inner (𝕜:=ℝ) (hi.add_const W)).div_const 2
  rw [real_inner_smul_left,inner_add_right,real_inner_self_eq_norm_sq,
    show shift M W*(‖W‖^2+‖W‖^2)/2=shift M W*‖W‖^2 by ring] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have hp := zero_lt_one.trans ht
  have hh := Real.log_pos ht
  change ⟪(log t)⁻¹ • (jacobi M f t-t • W),t⁻¹ • jacobi M f t+W⟫/2 =
    (‖jacobi M f t‖^2-t^2*‖W‖^2)/(2*t*log t)
  rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,inner_add_right,
    inner_add_right W,real_inner_smul_right,real_inner_smul_right W,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm W (jacobi M f t)]
  field_simp
  ring

lemma vanishing_pair (h : Outcome D f) :
    Tendsto (fun t => lengthAt f t^2/(2*t*log t)) atTop (𝓝 0) := by
  obtain ⟨_,s,b,_,hb⟩ := h
  have hl : Tendsto (fun t : ℝ => 2*t*log t) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (tendsto_id.const_mul_atTop (show (0:ℝ) < 2 from two_pos))
    filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (1:ℝ))] with t ht hh
    exact le_mul_of_one_le_right (mul_pos two_pos ht).le hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hl.const_div_atTop (b^2)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    exact div_nonneg (sq_nonneg _) (mul_pos (mul_pos two_pos (zero_lt_one.trans ht))
      (Real.log_pos ht)).le
  filter_upwards [eventually_ge_atTop s,hl.eventually (eventually_ge_atTop (0:ℝ))] with t ht hp
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2) hp

theorem pair_log (h : Outcome D f) (ho : Offset M f W B)
    (hi : Tendsto (fun t => t⁻¹ • jacobi M f t) atTop (𝓝 W)) :
    Logarithmic (inertiaAt M f) (outerMass M*‖W‖^2)
      (outerMass M*(shift M W*‖W‖^2)) := by
  have hl := ((vanishing_pair h).const_mul (innerMass M)).add
    ((radial_log ho hi).const_mul (outerMass M))
  rw [mul_zero,zero_add] at hl
  apply hl.congr
  intro t
  rw [Forward.split_size]
  ring

end Inertia

end Tidal.LongRange

end ThreeBody.Space
