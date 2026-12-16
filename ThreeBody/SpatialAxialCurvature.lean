module

public import ThreeBody.SpatialAxialDirection

/-! # Removing the unknown kinetic terms from the signed measurement -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (left right innerMass)
open BoundedPair (binding)

lemma Site.measured_curvature (j : Site M e D f s) (H : MaximalFlight M P V D f) :
    curvature M (jacobi M f s) (deriv (jacobi M f) s) * inertiaAt M f s^2 =
      Impact.exterior M (f s)^2 * inertiaAt M f s +
      Impact.exterior M (f s) * (2*dilationAt M f s^2 - spinSquare M P V) := by
  have hp := j.radius_pos
  have he : spinSquare M P V = inertiaAt M f s * (outerMass M*‖deriv (jacobi M f) s‖^2) -
      dilationAt M f s^2 := by linarith only [j.speed_id H]
  rw [he,j.inertia,j.expansion,curvature_eq hp,j.exterior_at]
  field_simp
  ring

theorem Eight.direction_data (mt : Eight (inertiaAt M f) s (inertiaAt N g) t)
    (j : Sight M e D f s d) (k : Sight N h F g t w)
    (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hs : signature M=signature N) (hc : marker M=marker N)
    (hj : spinSquare N Q W=spinSquare M P V)
    (hi : internal N h g t=internal M e f s)
    (ha : contrast M (aspect (jacobi M f s) d)=contrast N (aspect (jacobi N g t) w)) :
    Axial.signed M (jacobi M f s) d=Axial.signed N (jacobi N g t) w := by
  have hy := mt.seven.size
  have hv : dilationAt M f s=dilationAt N g t := by rw [dilationAt,dilationAt,mt.seven.rate]
  have ht : tide M (jacobi M f s) d=tide N (jacobi N g t) w := by
    rw [j.normalized_tide,k.normalized_tide,hy,hc,ha]
  have hx : curvature M (jacobi M f s) (deriv (jacobi M f) s)=
      curvature N (jacobi N g t) (deriv (jacobi N g) t) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (show 0 < inertiaAt M f s from j.law.apart).ne')
    rw [j.measured_curvature H,j.binding_value,hy,hv,hc,k.measured_curvature K,k.binding_value,hj]
  have hk := mt.skew j k
  rw [imprintSkew,imprintSkew,hs,hi,hx,ht,skewCoeff,skewCoeff] at hk
  have ho := mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<135/11) (sig_pos N)).ne'
    (add_left_cancel hk)
  apply mul_left_cancel₀ (Inertia.marker_pos M).ne'
  rw [←Axial.signed_eq M j.radius_pos,hc,←Axial.signed_eq N k.radius_pos,←j.inertia,←k.inertia,hy,ho]

end ThreeBody.Space.Tidal.LongRange.Impact
