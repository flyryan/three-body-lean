module

public import ThreeBody.SpaceFlyoutWaveMomentum

/-! # Dimensionless variables separating rotation, scale and distance -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w m n v : ℂ} {x y : E}
/-- Components of the normalized oscillator. Time remains the inner Sundman clock. -/
structure State where
  u : ℂ
  v : ℂ
  Z : ℝ
  S : ℝ
  K : ℝ

namespace State
variable (a₀ : State)

def A := a₀.u + Complex.I*a₀.v
def B := a₀.u - Complex.I*a₀.v
def ρ := ‖a₀.u‖^2
def θ := a₀.K - 3/2*(conj a₀.u*a₀.v).im
def ψ := a₀.ρ * a₀.θ * a₀.Z^2
def ratio := (a₀.Z:ℂ)*a₀.u^2/2
def F := (a₀.Z:ℂ)^2*(pullC (1-a₀.ratio)-pullC (1+a₀.ratio))
def G := -(3/2:ℝ)*a₀.Z^2*(pullC (1-a₀.ratio)+pullC (1+a₀.ratio)).re
def χ := (conj (a₀.u*a₀.v)*a₀.F).re/2
def torque := a₀.ρ*(conj a₀.u^2*a₀.F).im

def du := a₀.v - a₀.χ*a₀.u - Complex.I*a₀.ψ*a₀.u/2
def dv := -a₀.u + a₀.ρ*conj a₀.u*a₀.F/2 - Complex.I*a₀.ψ*a₀.v/2
def dZ := 2*a₀.χ*a₀.Z-a₀.ρ*a₀.S*a₀.Z^2
def dS := a₀.χ*a₀.S+a₀.ρ*(a₀.G+a₀.θ^2*a₀.Z^3)
def dK := -a₀.χ*a₀.K

lemma restore_A : (a₀.A+a₀.B)/2 = a₀.u := by rw [A,B]; ring
lemma restore_B : -Complex.I*(a₀.A-a₀.B)/2 = a₀.v := by
  rw [A,B]
  linear_combination -a₀.v * Complex.I_sq

end State

namespace Orbit
def code (o : Orbit) (q : ℝ → ℂ) (k s : ℝ) : State where
  u := q s / (o.scale s:ℂ)
  v := o.aux q s
  Z := o.scale s^2 / o.R s
  S := o.scale s * o.J s
  K := 3*k/(4*o.scale s)

structure Ready (o : Orbit) (q : ℝ → ℂ) (k s : ℝ) : Prop extends o.Lift q s where
  neg : o.h s < 0
  balance : o.H s = 3/4*(k-o.j s)

end Orbit

end Tidal.Shooting.Wave

end ThreeBody.Space
