module

public import ThreeBody.SpatialTubeFrequency

/-! # A cube root law for the fraction of launches with a close approach -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Tube
open Variation Spacing MeasureTheory
variable {k l b T s t δ ρ c a : ℝ} {φ : ℝ → ℝ}
variable {H : Curve φ}

/-- Replace the height parameter by an arbitrary physical distance. -/
lemma constant (hc : 0 < c) {q : ℝ} (hq : 0 < q) :
    3*c/(q*c^2)^((1:ℝ)/3) = 3*(c/q)^((1:ℝ)/3) := by
  rw [Real.mul_rpow hq.le (sq_nonneg c),Real.div_rpow hc.le hq.le]
  rw [←Real.rpow_natCast_mul hc.le 2,show ((2:ℕ):ℝ)*((1:ℝ)/3) = 2/3 by norm_num]
  rw [mul_comm (q ^ ((1:ℝ)/3)),←div_div]
  rw [coefficient hc,mul_div_assoc]

theorem close_length (g : Laws H c) :
    Tendsto (fun R : ℝ => volume.real (close φ R)/R^((1:ℝ)/3)) (𝓝[>] 0)
      (𝓝 (3*(c/quadratic H)^((1:ℝ)/3))) := by
  have hc := g.positive
  have hq := (quadratic_bounds H g.smooth).1
  have hp := power_scale (A:=fun r => volume.real (close φ r)) (m:=6) (n:=2)
    (c:=quadratic H*c^2) (by decide) (by positivity) (scaled_close g)
  rw [←constant hc hq]
  norm_num at hp ⊢
  exact hp

/-- The unsigned fraction of the full interval of starting velocities
meeting the physical distance request at least once. -/
def fraction (φ : ℝ → ℝ) (R : ℝ) :=
  volume.real (close φ R) / volume.real (Icc (-(1/100:ℝ)) (1/100))

theorem proportion (g : Laws H c) :
    Tendsto (fun R : ℝ => fraction φ R/R^((1:ℝ)/3)) (𝓝[>] 0)
      (𝓝 (150*(c/quadratic H)^((1:ℝ)/3))) := by
  have hh := (close_length g).mul_const 50
  rw [show 3*(c/quadratic H)^((1:ℝ)/3)*50 = 150*(c/quadratic H)^((1:ℝ)/3) by ring] at hh
  refine hh.congr ?_
  intro r
  unfold fraction
  rw [Real.volume_real_Icc]
  norm_num
  ring

end Tidal.Shooting.Slow.Tube

end ThreeBody.Space
