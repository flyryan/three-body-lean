module

public import ThreeBody.SpatialMagicRay

/-! # Agreement through fifteen for every radial outer velocity at this angle -/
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
variable {x y d A B w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {l v z : ℝ}

open Ambiguous
open Ejection.Line (pt)
variable {q p' u' v' : ℝ}


namespace Magic

lemma triple_sq (M : Masses) : 3*⟪point M,ray⟫^2=‖point M‖^2 := by
  have h := zero M
  rw [aspect,sub_eq_zero,div_eq_iff (pow_pos (apart M) 2).ne',one_mul] at h
  exact h

lemma ninth_zero (M : Masses) (a : ℝ) :
    Fork.ninth M (point M) (a • point M) ray=0 := by
  have hp := apart M
  rw [Fork.ninth,tideRate,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  suffices hl : 6*⟪point M,ray⟫*(a*⟪point M,ray⟫)/‖point M‖^5+
    (3/‖point M‖^5-15*⟪point M,ray⟫^2/‖point M‖^7)*(a*‖point M‖^2)=0 by
    rw [hl,mul_zero,mul_zero]
  field_simp
  linear_combination -3*a*triple_sq M

lemma slope (M : Masses) (a : ℝ) :
    Fork.rotatedSkew M (point M) (a • point M) ray=
      3*a*coreWeight M*(binding M*octupole M (point M) ray) := by
  have hr := apart M
  simp only [Fork.rotatedSkew,oddSlope,H3,A3,A2,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,coreWeight,octupole,oddPart]
  field_simp
  ring

namespace Twins
variable (h : Twins r s v q M N)
include h

lemma through_eight (e a : ℝ) :
    Fork.seven M e (point M) (a • point M) ray=Fork.seven N e (point N) (a • point N) ray ∧
    Fork.eighth M e (point M) (a • point M) ray=Fork.eighth N e (point N) (a • point N) ray := by
  have ht : tide M (point M) ray=tide N (point N) ray := by
    rw [unit_tide h.code₁ ray_unit,unit_tide h.code₂ ray_unit,zero,zero,contrast,contrast,
      zero_div,zero_div]
  constructor <;>
    simp only [Fork.seven,Fork.eighth,unit_size,expansion_rate,
      unit_field h.code₁,unit_field h.code₂,Ambiguous.internal h.code₁,Ambiguous.internal h.code₂,
      h.leading,ht,unit_curvature h.code₁,unit_curvature h.code₂,h.third]

lemma fifteenth (a : ℝ) :
    Fork.rotatedSkew M (point M) (a • point M) ray=
      Fork.rotatedSkew N (point N) (a • point N) ray := by
  rw [slope,slope,h.third,core_eq,core_eq,h.leading]

end Twins
end Magic

end ThreeBody.Space.Tidal.LongRange.Impact
