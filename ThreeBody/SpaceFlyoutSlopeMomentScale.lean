module

public import ThreeBody.SpaceFlyoutSlopePlaneResult

/-! # Fitting the shooting aperture to an arbitrarily small nonzero angular momentum -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Inclined
open BoundedPair (binding binding_pos)
open Flyout (left right)
open Tilt (base normal axis base_norm normal_norm axis_norm oblique)
variable {p q : ℝ} {K H W : E} {ξ : ℂ} {τ : ℂ → E} {F : ℂ → ℝ}

namespace Layout

variable (A : Layout M)

/-- The spin control may require choosing the length scale small.
The required speed and distance are then finite. -/
theorem prepare_norm (M : Masses) (e h : ℝ) (hj : 0 < j) :
    ∃ A : Layout M, -(A.budget/2) ≤ e ∧ h ≤ A.d ∧ A.Room (2*j) ∧
      innerMass M * A.margin ≤ j/100 := by
  have hb := binding_pos M
  have hg := gm_pos M
  have hm := inner_pos M
  let a := min (binding M/(2*(|e|+1))) (j^2/(innerMass M^2*gm M))
  have ha : 0 < a := by unfold a; exact lt_min (by positivity) (by positivity)
  obtain ⟨A,hA,hd,hR⟩ := choose M ha (2*j) h
  have he : A.a ≤ binding M/(2*(|e|+1)) := by rw [hA]; exact min_le_left _ _
  have hs : A.a ≤ j^2/(innerMass M^2*gm M) := by rw [hA]; exact min_le_right _ _
  refine ⟨A,?_,hd,hR,?_⟩
  · have hx : 2*(|e|+1) ≤ A.budget := by
      rw [budget,le_div_iff₀ A.ha]
      rw [le_div_iff₀ (by positivity)] at he
      linarith only [he]
    linarith only [hx,neg_abs_le e]
  rw [le_div_iff₀ (by positivity),←A.inner] at hs
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ j/100)
  unfold margin
  linarith only [hs]

def tiltComponent {M : Masses} (j : ℝ) (z : ℂ) :=
  √(j^2 - (4/5*innerMass M*z.im)^2) - 3/5*innerMass M*z.im

def rotate (j : ℝ) (z : ℂ) :=
  A.steer (-(innerMass M*z.re)) (tiltComponent (M:=M) j z)

lemma rotate_cont (j : ℝ) : Continuous (A.rotate j) := by
  unfold rotate tiltComponent steer
  fun_prop

lemma coordinate (hj : innerMass M*A.margin ≤ j/100) (hz : A.zone ξ) :
    |innerMass M*ξ.re| ≤ j/100 ∧ |innerMass M*ξ.im| ≤ j/100 := by
  rw [abs_mul,abs_mul,abs_of_pos (inner_pos M)]
  exact ⟨(mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm ξ).trans hz) (inner_pos M).le).trans hj,
    (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm ξ).trans hz) (inner_pos M).le).trans hj⟩

end Layout

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
