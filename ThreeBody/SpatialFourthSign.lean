module

public import ThreeBody.SpaceFlyoutCoulombImpactFourteen
public import ThreeBody.SpatialEveryThreshold

/-! # The sign of the fourth angular polynomial distinguishes aligned and tilted contacts -/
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
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {l v z : ℝ}


namespace Axial

def legendre (z : ℝ) := (35*z^4-30*z^2+3)/8

lemma fourth_pos (M : Masses) : 0 < A4 M :=
  mul_pos (a2_pos M) (add_pos (pow_pos (Flyout.left_pos M) 3)
    (pow_pos (Flyout.right_pos M) 3))

lemma quartic_form (M : Masses) (hx : 0 < ‖x‖) (d : E) :
    quartic M x d=binding M^4*A4 M/‖x‖^5*legendre (cosine x d) := by
  unfold quartic legendre cosine L4
  field_simp

lemma on_axis (M : Masses) (hx : 0 < ‖x‖) (ha : aspect x d=2) :
    0 < quartic M x d := by
  rw [cosine_sq] at ha
  have hc : cosine x d^2=1 := by linarith only [ha]
  have hi : legendre (cosine x d)=1 := by
    rw [legendre,show cosine x d^4=(cosine x d^2)^2 by ring,hc]
    norm_num
  rw [quartic_form M hx,hi,mul_one]
  exact div_pos (mul_pos (pow_pos (BoundedPair.binding_pos M) _) (fourth_pos M)) (pow_pos hx _)

lemma tilted_sign (hz : 1/3 ≤ z^2) (hk : z^2 ≤ 1/2) : legendre z < 0 := by
  have hi := mul_le_mul_of_nonneg_left hk (sq_nonneg z)
  unfold legendre
  linarith only [hi,hz]

lemma tilted (N : Masses) (hy : 0 < ‖y‖) (hl : 3 < l)
    (ha : aspect y w*(1+l)=2) : quartic N y w < 0 := by
  have hp : 0 < 1+l := by linarith
  have hi : 0 < aspect y w := pos_of_mul_pos_left (by rw [ha];norm_num) hp.le
  have hu : aspect y w < 1/2 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [hl,ha]
  rw [cosine_sq] at hi hu
  rw [quartic_form N hy]
  exact mul_neg_of_pos_of_neg
    (div_pos (mul_pos (pow_pos (BoundedPair.binding_pos N) _) (fourth_pos N)) (pow_pos hy _))
    (tilted_sign (by linarith only [hi]) (by linarith only [hu]))

end Axial

end ThreeBody.Space.Tidal.LongRange.Impact
