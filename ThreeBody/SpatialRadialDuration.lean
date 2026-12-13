module

public import ThreeBody.SpatialSizeSpeed

/-! # An exact differential identity for the radial comparison clock -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

variable {X : Triple3} {i : Choices} {P : Plan} {D : Set ℝ} {f : ℝ → Triple3}

namespace RadialTime

variable {I K v ell y₀ : ℝ}

/-- Duration of the radial comparison flight with the same size, size rate
and energy. Positive radial speed includes the trip out to the turning point. -/
def duration (ell I r : ℝ) := √I / ell * shape (speed I r / ell)

lemma duration_pos (hl : 0 < ell) (hi : 0 < I) (r : ℝ) : 0 < duration ell I r :=
  mul_pos (div_pos (Real.sqrt_pos.mpr hi) hl) (shape_pos _)

lemma duration_rest (ell I : ℝ) : duration ell I 0 = √I / ell * (π / 2) := by
  simp [duration,speed,shape_rest]

lemma duration_le (hl : 0 < ell) (hi : 0 < I) (hr : r ≤ 0) :
    duration ell I r ≤ √I / ell * (π / 2) := by
  rw [← shape_rest]
  exact mul_le_mul_of_nonneg_left (shape_mono.monotone
    (div_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg hr (Real.sqrt_nonneg _)) hl.le)) (by positivity)

lemma rate_identity (hx : 0 < a) (hl : 0 < ell) (he : ell^2 = -2*e)
    (v K b : ℝ) :
    b + (v*b/ell * shape (v/ell) +
      a/ell * (2*sensitivity (v/ell) * ((K/2 + e - v^2)/a*b/ell))) =
      sensitivity (v/ell)/ell^2 * (K-v^2) * b := by
  have h : e = -(ell^2)/2 := by linarith only [he]
  rw [h]
  unfold sensitivity shape
  field_simp
  ring

lemma total_rate (H : Run M e z) (hc : Clear z t) (hl : 0 < ell) (he : ell^2 = -2*e) :
    HasDerivAt (fun s => clock M e z s + duration ell (inertia M (z s)) (radial (z s)))
      (sensitivity (speed (inertia M (z t)) (radial (z t)) / ell) / ell^2 *
        excess (inertia M (z t)) (radial (z t)) (M.spread (vel M (z t))) * tick M e (z t)) t := by
  unfold excess
  rw [← rate_identity (Real.sqrt_pos.mpr (inertia_pos H t)) hl he]
  exact (H.clock_deriv t).add (((size_rate H hc).div_const ell).mul
    ((shape_deriv _).comp t ((speed_rate H hc).div_const ell)))

end RadialTime

end Horizon

end ThreeBody.Space
