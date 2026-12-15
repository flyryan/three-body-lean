module

public import ThreeBody.SpatialAverageGeometry

/-! # Exact exchange of angular momentum in Jacobi coordinates -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Beyond
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

/-- Ratio of the inner to the outer reduced mass. -/
def ratio (M : Masses) := M.total * left M * right M / M.m₁

lemma ratio_pos (M : Masses) : 0 < ratio M :=
  div_pos (mul_pos (mul_pos M.total_pos (Flyout.left_pos M)) (Flyout.right_pos M)) M.h₁

lemma balance (M : Masses) (y w : E) :
    moment (-(left M • y + right M • w))
       (left M • pull y + right M • pull w) =
      -(left M * right M) • moment (w-y) (pull y-pull w) := by
  ext i
  fin_cases i <;> simp [moment,pull] <;> ring

lemma exchange (M : Masses) (P : Triple3) :
    moment (Flyout.offset M P) (Flyout.offset M (M.accel P)) +
      ratio M • moment (pair P) (Bounds.field M P) = 0 := by
  have hp : Flyout.offset M P =
      -(left M • (P.2.1-P.1) + right M • (P.2.2-P.1)) := by
    rw [Flyout.offset_eq,smul_sub,smul_sub,
      show left M = 1-right M by linarith only [Flyout.split M]]
    module
  have hr : ratio M * (M.G*M.m₁) = M.G*M.total*(left M*right M) := by
    unfold ratio
    have h := M.h₁
    field_simp
  rw [hp,Flyout.offset_accel,Average.area_right,balance,Bounds.field,Average.area_right,
    smul_smul,smul_smul,hr,
    show pair P = (P.2.2-P.1)-(P.2.1-P.1) by unfold pair; abel]
  module

def outer (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  moment (jacobi M f t) (deriv (jacobi M f) t)

def combined (M : Masses) (f : ℝ → Triple3) (t : ℝ) := outer M f t + ratio M • BoundedPair.turn f t

end Tidal.Beyond

end ThreeBody.Space
