module

public import ThreeBody.SpaceFlyoutRadialSearch

/-! # The difference of the two external pulls at equal or unequal distances -/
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

/-- Rationalized difference of inverse cubes, with the squared distance
difference divided out. There is no singularity at equal positive lengths. -/
def secant (a b : ℝ) := (a^2+a*b+b^2) / ((a+b)*a^3*b^3)

lemma difference (ha : 0 < a) (hb : 0 < b) :
    (a^3)⁻¹-(b^3)⁻¹ = secant a b * (b^2-a^2) := by
  unfold secant
  have h := add_pos ha hb
  field_simp
  ring

lemma same (ha : 0 < a) : secant a a = 3/(2*a^5) := by
  unfold secant
  have hh := add_pos ha ha
  field_simp
  ring

lemma rescale (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    secant (t⁻¹*a) (t⁻¹*b) = t^5*secant a b := by
  unfold secant
  have h := add_pos ha hb
  have h' := add_pos (mul_pos (inv_pos.mpr ht) ha) (mul_pos (inv_pos.mpr ht) hb)
  field_simp

lemma area (x y : E) (a b : ℝ) :
    moment (a • x) (b • y) = (a*b) • moment x y := by
  ext i
  fin_cases i <;> simp [moment] <;> ring

lemma pull_moment (y w : E) :
    moment (w-y) (pull y-pull w) = ((‖y‖^3)⁻¹-(‖w‖^3)⁻¹) • moment (w-y) y := by
  ext i
  fin_cases i <;> simp [moment,pull] <;> ring

lemma squared (y w : E) : ⟪y+w,w-y⟫ = ‖w‖^2-‖y‖^2 := by
  rw [inner_add_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm w y]
  ring

end Tidal.Average

end ThreeBody.Space
