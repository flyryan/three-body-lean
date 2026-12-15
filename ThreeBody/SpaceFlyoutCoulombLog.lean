module

public import ThreeBody.SpaceFlyoutCoulombPeriodic

/-! # Reading the logarithmic correction in ordinary physical time -/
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
lemma Second.damp {k : ℝ → ℝ} (h : Second M W U C J Z)
    (hk : Tendsto k atTop (𝓝 0)) :
    Tendsto (fun t => k t • epoch M W t • ((epoch M W t)^2 • (J t-U)-C))
      atTop (𝓝 0) := by
  have he := (hk.smul h.2).add (vanish hk h.1)
  rw [smul_zero,add_zero] at he
  apply he.congr'
  filter_upwards with t
  rw [smul_sub,sub_add_cancel]

lemma Second.first (h : Second M W U C J Z) :
    Tendsto (fun t => t^2 • (J t-U)) atTop (𝓝 C) := by
  apply change_power (b:=epoch M W) 2 (epoch_top M W) (clock_ratio M W)
  have ht : Tendsto (fun t => (epoch M W t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (epoch_top M W)
  have he := (h.damp ht).add_const C
  rw [zero_add] at he
  apply he.congr'
  filter_upwards [(epoch_top M W).eventually (eventually_gt_atTop (0:ℝ))] with t ht
  rw [inv_smul_smul₀ ht.ne',sub_add_cancel]

lemma read_log {t q : ℝ} (ht : 1 < t) (hu : 0 < t+q*log t) (v C : E) :
    let u := t+q*log t
    (t/log t) • (t^2 • v-C) =
      ((t/u)^3/log t) • u • (u^2 • v-C) +
        (-q*(t/u)*(1+t/u)) • C := by
  let u := t+q*log t
  change (t/log t) • (t^2 • v-C) = ((t/u)^3/log t) • u • (u^2 • v-C) +
    (-q*(t/u)*(1+t/u)) • C
  have hp := Real.log_pos ht
  have hh : 0 < u := hu
  rw [smul_sub,smul_smul,smul_smul ((t/u)^3/log t),smul_sub,smul_smul,
    show t/log t*t^2=(t/u)^3/log t*u*u^2 by field_simp,
    show t/log t=(t/u)^3/log t*u - -q*(t/u)*(1+t/u) by
      field_simp
      unfold u
      ring]
  module

/-- The relative error of the leading spin term has a logarithmic component.
This additive formulation remains meaningful at a zero leading coefficient. -/
theorem Second.logarithm (h : Second M W U C J Z) :
    Tendsto (fun t => (t/log t) • (t^2 • (J t-U)-C)) atTop
      (𝓝 ((-2*shift M W) • C)) := by
  have hr := clock_ratio M W
  have hk := (hr.pow 3).div_atTop Real.tendsto_log_atTop
  have hu := ((hr.const_mul (-shift M W)).mul (hr.const_add 1)).smul_const C
  have he := (h.damp hk).add hu
  rw [zero_add,show -shift M W*1*(1+1)= -2*shift M W by ring] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (epoch_top M W).eventually (eventually_gt_atTop (0:ℝ))] with t ht hu
  exact (read_log (q:=shift M W) ht hu (J t-U) C).symm

end Tidal.LongRange

end ThreeBody.Space
