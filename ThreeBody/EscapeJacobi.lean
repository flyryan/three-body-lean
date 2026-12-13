module

public import ThreeBody.EscapeSphere
public import ThreeBody.PhysicalForces

/-! # The two physical Jacobi equations and the escape data -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

def cross (x y : ℂ) : ℝ := x.re*y.im - x.im*y.re

/-- Physical time in units with common mass and gravity one.
The two coordinates are q₂ − q₁ and q₃ − (q₁ + q₂)/2. -/
structure Jacobi (δ e : ℝ) (x u y v : ℝ → ℂ) : Prop where
  base : ∀ t, 0 < ‖x t‖
  minus : ∀ t, 0 < ‖y t - (1/2:ℝ) • x t‖
  plus : ∀ t, 0 < ‖y t + (1/2:ℝ) • x t‖
  dx : ∀ t, HasDerivAt x (u t) t
  dy : ∀ t, HasDerivAt y (v t) t
  du : ∀ t, HasDerivAt u ((-2:ℝ) • pull (x t) +
    (pull (y t - (1/2:ℝ) • x t) - pull (y t + (1/2:ℝ) • x t))) t
  dv : ∀ t, HasDerivAt v ((-3/2:ℝ) •
    (pull (y t - (1/2:ℝ) • x t) + pull (y t + (1/2:ℝ) • x t))) t
  energy : ∀ t, ‖u t‖^2/4 + ‖v t‖^2/3 - ‖x t‖⁻¹ - ‖y t - (1/2:ℝ) • x t‖⁻¹ -
    ‖y t + (1/2:ℝ) • x t‖⁻¹ = e
  neg : e < 0
  angular : ∀ t, cross (x t) (u t)/2 + 2/3 * cross (y t) (v t) = 0
  area : 0 < cross (x 0) (y 0)
  dot : 0 < ⟪x 0,y 0⟫
  short_minus : ‖y 0 - (1/2:ℝ) • x 0‖ < ‖x 0‖
  short_plus : ‖y 0 + (1/2:ℝ) • x 0‖ < ‖x 0‖
  close : ∀ t, CloseToCircle δ (x t) (y t)
  future : Tendsto (fun t => ‖y t‖) atTop atTop
  past : Tendsto (fun t => ‖y t‖) atBot atTop
  bounded : ∃ L, ∀ t, ‖x t‖ ≤ L

lemma Jacobi.smooth_positions {δ e : ℝ} {x u y v : ℝ → ℂ} (J : Jacobi δ e x u y v) :
    ContDiff ℝ 2 x ∧ ContDiff ℝ 2 y := by
  have h {f g k : ℝ → ℂ} (d : ∀ t, HasDerivAt f (g t) t)
      (dd : ∀ t, HasDerivAt g (k t) t) (hc : Continuous k) : ContDiff ℝ 2 f := by
    rw [show (2:WithTop ℕ∞) = 1 + 1 by norm_num,contDiff_succ_iff_deriv]
    refine ⟨fun t => (d t).differentiableAt,by simp,?_⟩
    rw [show deriv f = g by funext t; exact (d t).deriv,contDiff_one_iff_deriv]
    refine ⟨fun t => (dd t).differentiableAt,?_⟩
    rwa [show deriv g = k by funext t; exact (dd t).deriv]
  have hx : Continuous x := continuous_iff_continuousAt.mpr fun t => (J.dx t).continuousAt
  have hy : Continuous y := continuous_iff_continuousAt.mpr fun t => (J.dy t).continuousAt
  refine ⟨h J.dx J.du ?_,h J.dy J.dv ?_⟩ <;> unfold pull <;>
    fun_prop (disch := intro t; first | exact pow_ne_zero _ (J.base t).ne' |
      exact pow_ne_zero _ (J.minus t).ne' | exact pow_ne_zero _ (J.plus t).ne')

end ThreeBody.Release.Escape
