module

public import ThreeBody.EscapeSet
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Explicit unit shape coordinates for equal masses -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

abbrev Space3 := EuclideanSpace ℝ (Fin 3)

def CloseToCircle (δ : ℝ) (x y : ℂ) : Prop :=
  4 * √3 * |⟪x,y⟫| < δ * (3*‖x‖^2 + 4*‖y‖^2)

def sizeSq (x y : ℂ) := 3*‖x‖^2 + 4*‖y‖^2

/-- Equal-mass Hopf coordinates. Only total collapse lacks a unit shape.
Use x = q₂ − q₁ and y = q₃ − (q₁+q₂)/2. -/
def shape (x y : ℂ) : Space3 :=
  !₂[(3*‖x‖^2-4*‖y‖^2)/sizeSq x y,
      (4*√3*⟪x,y⟫)/sizeSq x y,
      (4*√3*(x.re*y.im-x.im*y.re))/sizeSq x y]

/-- This single great circle is fixed for the entire motion. -/
def circle : Set Space3 := {p | ‖p‖ = 1 ∧ p 1 = 0}

lemma close_neg {δ : ℝ} {x y : ℂ} : CloseToCircle δ x (-y) ↔ CloseToCircle δ x y := by
  rw [CloseToCircle,CloseToCircle,inner_neg_right,abs_neg,norm_neg]

end ThreeBody.Release.Escape
