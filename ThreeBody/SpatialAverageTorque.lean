module

public import ThreeBody.SpatialAverageSecant

/-! # Exact torque at the scale of the two distances to the escaping body -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (turn Outcome lengthAt)
open RadialPhase (Linear Repeats radial profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

def torque (M : Masses) (x y w : E) : E :=
  (M.G*M.m₁*secant ‖y‖ ‖w‖*⟪y+w,x⟫) • moment x y

/-- The tensor at the limiting direction, applied to an inner position. -/
def leading (M : Masses) (W x : E) : E :=
  (3*M.G*M.m₁*⟪W,x⟫/‖W‖^5) • moment x W

lemma area_right (x y : E) (b : ℝ) : moment x (b • y) = b • moment x y := by
  simpa only [one_smul,one_mul] using area x y 1 b

lemma measured (M : Masses) (hp : 0 < separation P) :
    moment (pair P) (Bounds.field M P) = torque M (pair P) (P.2.1-P.1) (P.2.2-P.1) := by
  obtain ⟨hy,hw⟩ := lt_min_iff.mp hp
  change 0 < ‖P.2.1-P.1‖ at hy
  change 0 < ‖P.2.2-P.1‖ at hw
  rw [Bounds.field,torque,area_right,
    show pair P = (P.2.2-P.1)-(P.2.1-P.1) by unfold pair; abel,
    pull_moment,difference hy hw,squared,smul_smul,←mul_assoc]

lemma scaled (M : Masses) (x : E) (ht : 0 < t) (hy : 0 < ‖y‖) (hw : 0 < ‖w‖) :
    torque M x (t⁻¹ • y) (t⁻¹ • w) = t^3 • torque M x y w := by
  rw [torque,torque,norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
    rescale ht hy hw,←smul_add,real_inner_smul_left,area_right,smul_smul,smul_smul]
  congr 1
  field_simp

lemma diagonal (M : Masses) (x : E) (hw : 0 < ‖W‖) :
    torque M x (-W) (-W) = leading M W x := by
  rw [torque,leading,norm_neg,same hw,inner_add_left,inner_neg_left,
    show moment x (-W) = (-1:ℝ) • moment x W by simpa using area_right x W (-1),smul_smul]
  congr 1
  ring

lemma quadratic (M : Masses) (W d : E) (r : ℝ) :
    leading M W (r • d) = r^2 • leading M W d := by
  rw [leading,leading,real_inner_smul_right,
    show moment (r • d) W = r • moment d W by simpa using area d W r 1,smul_smul,smul_smul]
  congr 1
  ring

end Tidal.Average

end ThreeBody.Space
