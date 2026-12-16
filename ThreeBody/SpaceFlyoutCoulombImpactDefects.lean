module

public import ThreeBody.SpaceFlyoutCoulombImpactGeometric

/-! # Rationalizing the inverse-distance remainders -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace Multipole

def r0 (z S u D : ℝ) := -sqDefect z S u/(D*(1+D*series z S u))

def r1 (z S u D : ℝ) :=
  ((z*u-S*u^2)*r0 z S u D+shiftDefect z S u)/D^2

def r2 (z S u D n h : ℝ) :=
  ((S*u*n-h)*u^2*r0 z S u D+powerDefect z S u n h)/D^2

structure Geometry (z S u D : ℝ) : Prop where
  square : D^2=scaleSq z S u
  normal : D≠0
  sign : 1+D*series z S u≠0

namespace Geometry
variable {z S D n h : ℝ} (j : Geometry z S u D)
include j

lemma base : D⁻¹=series z S u+u^6*r0 z S u D := by
  have hp := j.normal
  have hq := j.sign
  have he := legendre z S u
  rw [←j.square] at he
  rw [r0]
  field_simp
  linear_combination -he

lemma radial : (z*u-S*u^2)/D^3 = response z S u+u^6*r1 z S u D := by
  have hp := j.normal
  have he := legendre_radial z S u
  rw [←j.square] at he
  rw [r1,show (z*u-S*u^2)/D^3=(z*u-S*u^2)*D⁻¹/D^2 by field_simp,j.base]
  field_simp
  linear_combination he

lemma moving (n h : ℝ) :
    (S*u*n-h)/D^3 = power z S u n h+u^4*r2 z S u D n h := by
  have hp := j.normal
  have he := legendre_power z S u n h
  rw [←j.square] at he
  rw [r2,show (S*u*n-h)/D^3=(S*u*n-h)*D⁻¹/D^2 by field_simp,j.base]
  field_simp
  linear_combination he

end Geometry

end Multipole

end Impact

end Tidal.LongRange

end ThreeBody.Space
