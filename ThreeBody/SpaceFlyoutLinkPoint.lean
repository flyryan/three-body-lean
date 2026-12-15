module

public import ThreeBody.SpaceFlyoutLinkRunway

/-! # A real comparison system for a family of high exterior speeds -/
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
  {T S U t s a b c d v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Slow

open RadialPhase (instant outside)
open Tilt (mass base normal axis initial)
variable {p q : ℝ} {f' : ℝ → Triple3} {D' : Set ℝ} {α' : ℝ → ℝ}

/-- The coordinates used for comparison. The pair coordinates include
w=r dx/dt, the specific energy h and the eccentricity vector a.
The outer velocity v is in physical time. At contact w=0. -/
structure Point where
  x : E
  w : E
  h : ℝ
  a : E
  j : E
  y : E
  v : E

namespace Point
variable (z : Point)
def r := ‖z.x‖
def o := (2*z.h) • z.x - (2:ℝ) • z.a
def F := tide z.x z.y
def G := farForce z.x z.y
def dw := z.r^2 • z.F
def dh := ⟪z.w,z.F⟫
def da := reaction 2 z.x z.w z.F
def dO := ripple z.x z.w z.F
def dj := z.r • moment z.x z.F
def dy := z.r • z.v
def dv := z.r • z.G
lemma r_nonneg : 0 ≤ z.r := norm_nonneg _

end Point

structure Band (b : ℝ) (z : Point) : Prop where
  floor : 480 ≤ b
  high : b+2 ≤ ⟪axis,z.y⟫
  energy : z.h ∈ Icc (-(21/10)) (-(19/10))
  short : z.r ≤ 11/10
  moderate : ‖z.w‖ ≤ 11/10
  tidal : ‖z.F‖ ≤ (11/5)/b^3
  gravity : ‖z.G‖ ≤ 3/b^2

structure System (z : ℝ → Point) (s : ℝ) : Prop where
  impulse : HasDerivAt (fun t => (z t).w) ((z s).o + (z s).dw) s
  oscillator : HasDerivAt (fun t => (z t).o) ((2*(z s).h) • (z s).w + (z s).dO) s
  energy : HasDerivAt (fun t => (z t).h) (z s).dh s
  vector : HasDerivAt (fun t => (z t).a) (z s).da s
  rotation : HasDerivAt (fun t => (z t).j) (z s).dj s
  outside : HasDerivAt (fun t => (z t).y) (z s).dy s
  velocity : HasDerivAt (fun t => (z t).v) (z s).dv s

def release (p k : ℝ) : Point :=
  ⟨base,k • normal,k^2/2-2,(k^2/2-1) • base,moment base (k • normal),
    (500:ℝ) • axis,p • axis⟩

structure Stream (p k : ℝ) (z : ℝ → Point) : Prop where
  large : 1 ≤ p
  small : |k| ≤ 1/100
  start : z 0 = release p k
  box : ∀ t ≥ 0, ∀ q, 1 ≤ q → q ≤ slope p → Band (runway q t) (z t)
  slow : ∀ t ≥ 0, ‖(z t).v‖ ≤ 21/10*slope p
  motion : ∀ t ≥ 0, System z t

def observe (g : Leg mass f) (t : ℝ) : Point :=
  ⟨pair (f t),impulse f t,instant mass g.e f t,lenz mass f t,BoundedPair.turn f t,
    jacobi mass f t,deriv (jacobi mass f) t⟩

lemma two : gm mass = 2 := by norm_num [gm,Tilt.mass]
lemma observed_F (g : Leg mass f) (t : ℝ) :
    (observe g t).F = Bounds.field mass (f t) := tide_eq (f t)
lemma observed_G (g : Leg mass f) (t : ℝ) :
    (observe g t).G = Ejection.force mass f t := far_eq f t
lemma observed_O (g : Leg mass f) (t : ℝ) :
    (observe g t).o = core mass g.e f t := by rw [core,two];rfl

end Slow

end Shooting
end Tidal

end ThreeBody.Space
