module

public import ThreeBody.SpaceFlyoutCoulombExcess

/-! # Three scalar observations from the moment of inertia -/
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
/-- The leading coefficient, measurable from the scalar trace alone. -/
def Quadratic (p : ℝ → ℝ) (a : ℝ) :=
  Tendsto (fun t => p t / t^2) atTop (𝓝 a)

/-- The term of order t log t, whenever the larger t^(4/3) term vanishes. -/
def Logarithmic (p : ℝ → ℝ) (a b : ℝ) :=
  Tendsto (fun t => (p t-a*t^2)/(2*t*Real.log t)) atTop (𝓝 b)

/-- Cube the centred residual to avoid taking fractional powers. -/
def Fractional (p : ℝ → ℝ) (a c : ℝ) :=
  Tendsto (fun t => (p t-a*t^2)^3 / t^4) atTop (𝓝 c)

theorem Logarithmic.small (h : Logarithmic p a b) : Fractional p a 0 := by
  have ht : Tendsto (fun t : ℝ => log t ^ 3/t) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  have he := ((show Tendsto _ _ _ from h).pow 3).mul (ht.const_mul 8)
  rw [mul_zero,mul_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t hh
  have hp := zero_lt_one.trans hh
  have hl := Real.log_pos hh
  field_simp
  norm_num

theorem Logarithmic.leading (h : Logarithmic p a b) : Quadratic p a := by
  unfold Logarithmic at h
  have hs := ((h.mul (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 2))).add_const a
  rw [mul_zero,mul_zero,zero_add] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t hh
  have hp := zero_lt_one.trans hh
  have hl := Real.log_pos hh
  rw [id_eq]
  field_simp
  ring

lemma leading_radius (g : Forward M e D f)
    (h : Tendsto (fun t => radiusAt M f t/t) atTop (𝓝 a)) :
    Quadratic (inertiaAt M f) (a^2) := by
  apply (h.pow 2).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [div_pow,g.rad_sq ht]

lemma cycle_trace (M : Masses) (f : ℝ → Triple3) :
    inertiaAt (masses M) (Ejection.Cycle.next f) = inertiaAt M f :=
  funext fun _ => Ejection.Cycle.spread M _

end Inertia

end Tidal.LongRange

end ThreeBody.Space
