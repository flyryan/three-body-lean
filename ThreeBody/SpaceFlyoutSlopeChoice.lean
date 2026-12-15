module

public import ThreeBody.SpaceFlyoutSlopeScale

/-! # Choosing a launch scale for any energy and angular momentum budget -/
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
open Flyout (left right offset)
open Tilt (base normal axis base_norm normal_norm axis_norm oblique)
variable {p q : ℝ} {K H W : E} {ξ : ℂ} {τ : ℂ → E} {F : ℂ → ℝ}

namespace Layout

variable (A : Layout M)

def Room (j : ℝ) : Prop :=
  |j| + innerMass M*A.margin ≤ outerMass M*A.R*(A.b/100)

/-- Arbitrarily large distances are available. Only scalar arithmetic
and two positive square roots enter the choice of scales. -/
theorem choose (M : Masses) (ha : 0 < a) (j h : ℝ) :
    ∃ A : Layout M, A.a = a ∧ h ≤ A.d ∧ A.Room j := by
  have hx := gm_pos M
  have hm := inner_pos M
  have hn := outer_pos M
  let u := √(gm M / a)
  have hu : 0 < u := by unfold u;positivity
  have hu' : a*u^2 = gm M := by
    rw [show u^2 = gm M/a from Real.sq_sqrt (by positivity)]
    field_simp
  let w := √(innerMass M*u^2 / (4*outerMass M))
  have hw : 0 < w := by unfold w; positivity
  have hw' : innerMass M*u^2 = 4*outerMass M*w^2 := by
    rw [show w^2 = innerMass M*u^2 / (4*outerMass M) from Real.sq_sqrt (by positivity)]
    field_simp
  let d := max (max 1 h) (max (500*a)
    (max (1000*Detection.gravity M/w^2) (max (1000000*(M.G*M.m₁*a/u)/w)
    ((|j|+innerMass M*(a*u/100))/(outerMass M*(w/100))))))
  have hd : 1 ≤ d := (le_max_left _ h).trans (le_max_left _ _)
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hs : 500*a ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have ht : 1000*Detection.gravity M/w^2 ≤ d :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hi : 1000000*(M.G*M.m₁*a/u)/w ≤ d :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hk : (|j|+innerMass M*(a*u/100))/(outerMass M*(w/100)) ≤ d :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  rw [div_le_iff₀ (by positivity)] at ht hi hk
  have hf : Detection.gravity M/d ≤ w^2/1000 := by
    rw [div_le_div_iff₀ hd' (by norm_num)]
    linarith only [ht]
  have hg : M.G*M.m₁*a/u / (w*d^2) ≤ 1/1000000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hi,mul_le_mul_of_nonneg_left (show d ≤ d^2 by nlinarith only [hd]) hw.le]
  refine ⟨⟨a,u,w,d,ha,hu,hw,hu',hw',hs,hf,hg⟩,rfl,(le_max_right 1 h).trans
    (le_max_left _ _),?_⟩
  change |j|+innerMass M*(a*u/100) ≤ outerMass M*(d+2*a)*(w/100)
  linarith only [hk,mul_pos (mul_pos hn ha) hw]

theorem prepare_all (M : Masses) (e j h : ℝ) :
    ∃ A : Layout M, -(A.budget/2) ≤ e ∧ h ≤ A.d ∧ A.Room j := by
  have hb := binding_pos M
  let a := binding M/(2*(|e|+1))
  have ha : 0 < a := by unfold a;positivity
  obtain ⟨A,hA,hd,hj⟩ := choose M ha j h
  refine ⟨A,?_,hd,hj⟩
  have he : A.budget = 2*(|e|+1) := by rw [budget,hA];unfold a;field_simp
  rw [he]
  linarith only [neg_abs_le e]

end Layout

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
