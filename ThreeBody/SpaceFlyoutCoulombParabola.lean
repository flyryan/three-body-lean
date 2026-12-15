module

public import ThreeBody.SpaceFlyoutCoulombBrake
public import Mathlib.Analysis.Calculus.LHopital

/-! # The exact parabolic law of an escaping spectator -/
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

open Ejection (Short radialSpeed radialAccel distance)
open Ejection.Cycle (masses)
open Detection (rho innerRadius outerRadius gravity positive_gravity)
open Forward (split_size)
open BoundedPair (binding binding_pos)
namespace Drifting

variable {d₀ ℓ₀ : ℝ}
open Shooting.Inclined (total angular_vector vector_eq)

namespace Remote
variable (j : Remote M e D f)

include j
variable (he : ¬ Ejected D f)
include he

lemma kinetic :
    Tendsto (fun t => radialSpeed M f t ^ 2 * rho M f t) atTop (𝓝 (2*Detection.gravity M)) := by
  have h₁ : Tendsto (fun t => radialSpeed M f t^2) atTop (𝓝 0) := by
    simpa using (j.slow he).pow 2
  have h₂ := tendsto_inv_atTop_zero.comp j.outside
  simp only [Function.comp_def] at h₂
  simp_rw [←div_inv_eq_mul _ (rho M f _)]
  refine HasDerivAt.lhopital_zero_atTop
    (f':=fun t => 2*radialSpeed M f t*radialAccel M f t)
    (g':=fun t => -radialSpeed M f t / rho M f t^2) ?_ ?_ ?_ h₁ h₂ ?_
  · filter_upwards [j.derivatives] with t ht
    convert! ht.2.2.pow 2 using 1
    norm_num
  · filter_upwards [j.derivatives] with t ht
    exact ht.2.1.inv ht.1.ne'
  · filter_upwards [j.derivatives,j.outward] with t ht hu
    exact div_ne_zero (neg_ne_zero.mpr hu.ne') (pow_ne_zero 2 ht.1.ne')
  have hz := j.radial_law.const_mul (-2)
  rw [show -2 * -Detection.gravity M = 2*Detection.gravity M by ring] at hz
  apply hz.congr'
  filter_upwards [j.derivatives,j.outward] with t ht hu
  have hp := ht.1
  field_simp

lemma speed :
    Tendsto (fun t => radialSpeed M f t * √(rho M f t))
      atTop (𝓝 (√(2*Detection.gravity M))) := by
  apply (j.kinetic he).sqrt.congr'
  filter_upwards [j.outward] with t ht
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le]

lemma rate :
    Tendsto (fun t => (rho M f t * √(rho M f t))/t) atTop
      (𝓝 (3/2*√(2*Detection.gravity M))) := by
  apply Channel.ratio _ ((j.speed he).const_mul (3/2))
  filter_upwards [j.derivatives] with t ht
  obtain ⟨hr,hd,_⟩ := ht
  convert! hd.mul (hd.sqrt hr.ne') using 1
  have hy := Real.sqrt_pos.mpr hr
  field_simp
  rw [Real.sq_sqrt hr.le]
  ring

theorem parabolic :
    Tendsto (fun t => rho M f t ^ 3 / t^2) atTop (𝓝 (9/2*Detection.gravity M)) := by
  have hh := (j.rate he).pow 2
  rw [mul_pow,Real.sq_sqrt (mul_pos two_pos (positive_gravity M)).le,
    show (3/2:ℝ)^2*(2*Detection.gravity M)=9/2*Detection.gravity M by ring] at hh
  apply hh.congr
  intro t
  rw [div_pow,mul_pow,Real.sq_sqrt (show 0 ≤ rho M f t from norm_nonneg _),pow_succ _ 2]

end Remote

end Drifting

end Tidal.LongRange

end ThreeBody.Space
