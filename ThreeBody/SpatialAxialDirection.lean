module

public import ThreeBody.SpatialAxialScale

/-! # A dimensionless form of the signed eighth measurement -/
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

namespace Axial

def cosine (x d : E) := ⟪x,d⟫/‖x‖

lemma cosine_sq (x d : E) : aspect x d = 3*cosine x d^2-1 := by
  rw [aspect,cosine,div_pow,mul_div_assoc]

lemma odd_axis (hx : 0 < ‖x‖) (d : E) :
    6*‖x‖^4*oddPart x d = cosine x d*(5*aspect x d-4) := by
  rw [oddPart,cosine,aspect]
  field_simp
  ring

lemma weight_eq (M : Masses) :
    marker M * weight M =
      binding M*(M.G*M.m₁)*outerMass M^2*(1+ratioOf M) := by
  have h := M.total_pos
  have ha := M.h₁
  have hb := add_pos M.h₂ M.h₃
  rw [weight,ratioOf,share,left,right,binding,marker,outerMass]
  field_simp
  rw [Echo.total_sum]
  ring

def signed (M : Masses) (x d : E) :=
  weight M*imbalance M*cosine x d*((5*aspect x d-4)/(1+ratioOf M))

lemma signed_eq (M : Masses) (hx : 0 < ‖x‖) (d : E) :
    6*(outerMass M * ‖x‖^2)^2 * (binding M * octupole M x d) =
    marker M * signed M x d := by
  have hp : 1 + ratioOf M ≠ 0 := by have := ratio_pos M; positivity
  simp only [signed,octupole,←mul_assoc,weight_eq]
  rw [imbalance]
  field_simp
  linear_combination binding M*(M.G*M.m₁)*outerMass M^2*(left M-right M) * odd_axis hx d

end Axial

end ThreeBody.Space.Tidal.LongRange.Impact
