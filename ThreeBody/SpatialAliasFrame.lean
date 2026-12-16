module

public import ThreeBody.SpatialAliasTwin

/-! # A common physical scale and radial rate -/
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
open Axial
open Ejection.Line (pt)
namespace Ambiguous
variable {q v l m z i u' : ℝ}

def radius (M : Masses) := (√(outerMass M))⁻¹

def point (M : Masses) := pt (radius M)

lemma radius_pos (M : Masses) : 0 < radius M :=
  inv_pos.mpr (Real.sqrt_pos.mpr (outer_pos M))

lemma distance (M : Masses) : ‖point M‖=radius M := by
  rw [point,Ejection.Line.pt_norm,abs_of_pos (radius_pos M)]

lemma apart (M : Masses) : 0 < ‖point M‖ := (distance M).symm ▸ radius_pos M

lemma unit_size (M : Masses) : outerMass M*‖point M‖^2=1 := by
  rw [distance,radius,inv_pow,Real.sq_sqrt (outer_pos M).le,mul_inv_cancel₀ (outer_pos M).ne']

lemma cosine_one (M : Masses) : cosine (point M) (pt 1)=1 := by
  rw [cosine,distance,point]
  have hp := radius_pos M
  simp [dot3,pt,hp.ne']

lemma axial (M : Masses) : aspect (point M) (pt 1)=2 := by
  rw [cosine_sq,cosine_one]; norm_num

lemma expansion_rate (M : Masses) (a : ℝ) :
    outerMass M*⟪point M,a • point M⟫=a := by
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,mul_left_comm,unit_size,mul_one]

lemma kinetic (M : Masses) (a : ℝ) :
    outerMass M*‖a • point M‖^2=a^2 := by
  rw [norm_smul,mul_pow,mul_left_comm,unit_size,mul_one,Real.norm_eq_abs,sq_abs]

lemma unit_field (hm : marker M=1) : Fork.outside M (point M)=1 := by
  have hp := outer_pos M
  have hr := apart M
  have hg := Detection.positive_gravity M
  have hx : 0 < Fork.outside M (point M) := by unfold Fork.outside; positivity
  apply (sq_eq_sq₀ hx.le zero_le_one).mp
  have hv : Fork.outside M (point M)^2*(outerMass M*‖point M‖^2)=marker M := by
    rw [Fork.outside,marker,Detection.gravity]
    field_simp
  simpa only [unit_size,hm,mul_one,one_pow] using hv

lemma internal (hm : marker M=1) (e a : ℝ) :
    Fork.energy M e (point M) (a • point M)=e+1-a^2/2 := by
  rw [Fork.energy,unit_field hm,kinetic]

end Ambiguous

end ThreeBody.Space.Tidal.LongRange.Impact
