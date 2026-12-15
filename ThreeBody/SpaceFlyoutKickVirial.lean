module

public import ThreeBody.SpaceFlyoutKickSpeed

/-! # A virial primitive whose derivative has no singular denominator -/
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
namespace Tilt

variable {p q : ℝ} {speed : ℝ → ℝ}

open RadialPhase (instant outside)
variable {R u F W j' : ℝ}
namespace Kick

/-- Here d is the radial pairing x⋅x', j is signed spin, and F is x⋅tide.
The extra spin square cancels the singular j²/r contribution exactly. -/
def weight (r j : ℝ) := r^2+5/4*r+5/8*j^2
def first (r j d : ℝ) := weight r j*d
def second (r : ℝ) := r^4/4+5/12*r^3

def defect (r j d h F W : ℝ) :=
  (h+2)*(6*r^2+5*r)+(5/4*h-2)*j^2+5/4*j*W*d+weight r j*F

def one (r j d h F W : ℝ) := 15/2-12*r^2+defect r j d h F W
def two (r j d : ℝ) := first r j d - 5/8*j^2*d

variable {a₁ a₂ a₃ : ℝ → ℝ}

lemma derivative_first (hr : 0 < r)
    (hs : d^2 = 2*h*r^2+4*r-j^2) (h₁ : a₁ t = r) (h₂ : a₂ t = j) (h₃ : a₃ t = d)
    (hd : HasDerivAt a₁ (d/r) t) (hj : HasDerivAt a₂ W t)
    (hv : HasDerivAt a₃ (2*h+2/r+F) t) :
    HasDerivAt (fun t => first (a₁ t) (a₂ t) (a₃ t)) (one r j d h F W) t := by
  convert! (((hd.pow 2).add (hd.const_mul (5/4))).add
    ((hj.pow 2).const_mul (5/8))).mul hv using 1
  simp only [one,defect,weight,Pi.add_apply,Pi.pow_apply,h₁,h₂,h₃]
  field_simp
  linear_combination -(128*r+80)*hs

lemma derivative_second (hr : 0 < r) (h₁ : a₁ t = r) (hd : HasDerivAt a₁ (d/r) t) (j : ℝ) :
    HasDerivAt (fun t => second (a₁ t)) (two r j d) t := by
  convert! ((hd.pow 4).div_const 4).add ((hd.pow 3).const_mul (5/12)) using 1
  simp only [two,first,weight,h₁]
  field_simp
  ring

/-- Bounds used at each instant. No lower bound away from zero on r
is needed in the error estimate. -/
structure Data (r j d h F W : ℝ) : Prop where
  positive : 0 < r
  extent : r ≤ 11/10
  spin : |j| ≤ 1/200000
  pair : |d| ≤ 11/10
  drift : |h+2| ≤ 1/200000
  effect : |F| ≤ 1/40000000
  torque : |W| ≤ 1/40000000

end Kick

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
