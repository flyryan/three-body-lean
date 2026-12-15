module

public import ThreeBody.SpaceFlyoutRadialError

/-! # The limiting profile solves the rectilinear two-body equation -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace RadialPhase
open BoundedPair (Tail Outcome lengthAt clearance)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
def slope (a : ℝ) := sin (anomaly a) / profile a

lemma anomaly_deriv (h : profile a ≠ 0) : HasDerivAt anomaly (profile a)⁻¹ a :=
  HasDerivAt.of_local_left_inverse anomaly.continuous.continuousAt (mean_rate _)
    h (Eventually.of_forall mean_anomaly)

lemma profile_deriv (h : profile a ≠ 0) : HasDerivAt profile (slope a) a := by
  convert! (anomaly_deriv h).cos.const_sub 1 using 1
  unfold slope
  ring

lemma slope_deriv (h : profile a ≠ 0) : HasDerivAt slope (-1 / profile a ^ 2) a := by
  convert! (anomaly_deriv h).sin.div (profile_deriv h) h using 1
  unfold slope
  field_simp
  unfold profile
  linear_combination sin_sq_add_cos_sq (anomaly a)

lemma slope_energy (h : profile a ≠ 0) : slope a ^ 2 / 2 - 1 / profile a = -1/2 := by
  unfold slope
  field_simp
  unfold profile
  linear_combination sin_sq_add_cos_sq (anomaly a)

/-- Collision-ejection solution of the two-body problem for gravitational
parameter k and specific energy -l²/2. -/
def radial (k l θ t : ℝ) := (k/l^2)*profile (l^3/k*t+θ)

def radialVelocity (k l θ t : ℝ) := l * slope (l^3/k*t+θ)

variable {θ : ℝ}

lemma regular (h : 0 < radial k l θ t) : profile (l^3/k*t+θ) ≠ 0 := by
  intro hx
  rw [radial,hx,mul_zero] at h
  exact (lt_irrefl 0) h

lemma radial_deriv (hk : 0 < k) (hl : 0 < l) (h : 0 < radial k l θ t) :
    HasDerivAt (radial k l θ) (radialVelocity k l θ t) t := by
  have hm : HasDerivAt (fun u => l^3/k*u+θ) (l^3/k) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (l^3/k)).add_const θ)
  convert! ((profile_deriv (regular h)).comp t hm).const_mul (k/l^2) using 1
  unfold radialVelocity
  field_simp

lemma radial_acceleration (hk : 0 < k) (hl : 0 < l) (h : 0 < radial k l θ t) :
    HasDerivAt (radialVelocity k l θ) (-k / radial k l θ t ^ 2) t := by
  have hm : HasDerivAt (fun u => l^3/k*u+θ) (l^3/k) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (l^3/k)).add_const θ)
  convert! ((slope_deriv (regular h)).comp t hm).const_mul l using 1
  have he := regular h
  unfold radial
  field_simp

lemma radial_energy (hk : 0 < k) (hl : 0 < l) (h : 0 < radial k l θ t) :
    radialVelocity k l θ t ^ 2 / 2 - k / radial k l θ t = -l^2/2 := by
  have hv : k / radial k l θ t = l^2 / profile (l^3/k*t+θ) := by
    have he := regular h
    unfold radial
    field_simp
  rw [hv,radialVelocity]
  linear_combination l^2 * slope_energy (regular h)

lemma radial_cont (k l θ : ℝ) : Continuous (radial k l θ) :=
  continuous_const.mul (profile_cont.comp
    ((continuous_const.mul continuous_id').add continuous_const))

lemma radial_periodic (θ : ℝ) (hk : 0 < k) (hl : 0 < l) :
    Function.Periodic (radial k l θ) (2*π/(l^3/k)) := by
  intro t
  have he : l^3/k * (t+2*π/(l^3/k)) + θ = (l^3/k*t+θ) + 2*π := by
    rw [mul_add,mul_div_cancel₀ _ (div_pos (pow_pos hl _) hk).ne']
    ring
  rw [radial,radial,he,profile_periodic _]

lemma radial_zero (θ t : ℝ) (hk : 0 < k) (hl : 0 < l) :
    radial k l θ t = 0 ↔ ∃ n : ℤ, (n:ℝ)*(2*π) = l^3/k*t+θ := by
  rw [radial,mul_eq_zero,or_iff_right (div_pos hk (sq_pos_of_pos hl)).ne',profile_zero]

end RadialPhase
end Tidal

end ThreeBody.Space
