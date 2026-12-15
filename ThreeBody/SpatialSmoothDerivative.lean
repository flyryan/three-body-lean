module

public import ThreeBody.SpatialSmoothTail

/-! # A strict derivative of the infinite-time angular momentum, including collision launches -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Variation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x y v : X} {w η ε δ B K L M R : ℝ} {F : X → X} {z : ℝ → ℝ → X}
  {k l b T s t : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

variable (H : Curve φ)
include H

/-- Collision is allowed for the base launch and for either comparison launch. -/
theorem derivative (hk : |k| < 1/100) (hv : ContDiffAt ℝ 1 φ k) :
    HasStrictDerivAt (finalSpin φ) (deriv (finalSpin φ) k) k := by
  have hh : ∃ v, HasStrictDerivAt (finalSpin φ) v k := by
    apply strict_approx
    intro ε he
    have hu : Tendsto (runway 1) atTop atTop :=
      tendsto_atTop_add_const_left _ _
        (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<9/20*1))
    obtain ⟨s,hs,hc⟩ := ((eventually_ge_atTop (0:ℝ)).and
      ((hu.const_div_atTop 3).eventually (gt_mem_nhds he))).exists
    refine ⟨finiteSpin H s,finite_spin H hk hv hs,?_⟩
    filter_upwards [both (interior hk)] with u h
    exact (quot_diff H hs h.1 h.2.1 h.2.2).trans hc.le
  obtain ⟨v,h⟩ := hh
  rw [h.hasDerivAt.deriv]
  exact h

lemma slope_error (hk : |k| < 1/100) (hv : ContDiffAt ℝ 1 φ k) :
    |deriv (finalSpin φ) k-1| ≤ 1/160 := by
  have hd := strict.mp (derivative H hk hv)
  apply le_of_tendsto (hd.sub_const 1).abs
  filter_upwards [both (interior hk)] with u h
  have he := distortion (H.fast _) (H.fast _) h.1 h.2.1 (H.shift h.1 h.2.1)
  rw [←Real.norm_eq_abs,norm_quot _ _ h.2.2,div_le_iff₀
    (abs_pos.mpr (sub_ne_zero.mpr h.2.2)),Real.norm_eq_abs,smul_eq_mul,mul_one,div_mul_eq_mul_div,
    one_mul]
  exact he

theorem positive_response (hk : |k| < 1/100) (hv : ContDiffAt ℝ 1 φ k) :
    159/160 ≤ deriv (finalSpin φ) k ∧ deriv (finalSpin φ) k ≤ 161/160 := by
  have he := abs_le.mp (slope_error H hk hv)
  constructor <;> linarith only [he.1,he.2]

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
