module

public import ThreeBody.SpatialFourthLimit

/-! # Expressing the fourth angular measurement in the mass share and inclination -/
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

def fourth (a : ℝ) := 35*a^2-20*a-28

lemma fourth_angle (x d : E) : fourth (aspect x d)=72*legendre (cosine x d) := by
  rw [cosine_sq,fourth,legendre]
  ring

lemma pair_product (M : Masses) : binding M=A0 M*weight M := by
  have hm := M.h₁
  have hp := add_pos M.h₂ M.h₃
  rw [binding,A0,weight,ratioOf,share,left,right]
  field_simp

lemma second (M : Masses) : A2 M=A0 M*share M := by
  have hp := add_pos M.h₂ M.h₃
  rw [A2,A0,share,innerMass,left,right]
  field_simp

lemma fourth_share (M : Masses) :
    A4 M=A0 M*share M*(1-3*share M) := by
  rw [A4,second]
  congr 1
  rw [share]
  have hi := Flyout.split M
  linear_combination (left M^2-left M*right M+right M^2+left M+right M+1) * hi

lemma share_small (M : Masses) : 0 < 1-3*share M := by
  have h := sq_nonneg (imbalance M)
  rw [imbalance_sq] at h
  linarith only [h]

lemma normalized (M : Masses) (hx : 0 < ‖x‖) (d : E) :
    72*quartic M x d=(A0 M/‖x‖)^5*weight M^4*share M*(1-3*share M)*fourth (aspect x d) := by
  rw [quartic_form M hx,pair_product,fourth_share,fourth_angle]
  ring

lemma at_contact (j : Sight M e D f t d) :
    72*quartic M (jacobi M f t) d=Impact.exterior M (f t)^5*weight M^4*share M*
      (1-3*share M)*fourth (aspect (jacobi M f t) d) := by
  rw [normalized M j.radius_pos,polarity,j.exterior_at]

lemma transform (ha : a=b*(1+l)) (hl : 0<l) :
    (1+l)*fourth b < fourth a := by
  rw [ha,fourth,fourth]
  linarith only [hl,mul_nonneg (sq_nonneg b) hl.le,sq_nonneg (b*l)]

end Axial

end ThreeBody.Space.Tidal.LongRange.Impact
