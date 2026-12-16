module

public import ThreeBody.SpaceFlyoutCoulombImpactDefects

/-! # Expansions along one line of force -/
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

def defect0 (R r z A k : ℝ) :=
  (k/R^2)^6*r0 z (R^2) (k/R^2*r) (A/R)/R
def defect1 (R r z A k : ℝ) :=
  (k/R^2)^6*r1 z (R^2) (k/R^2*r) (A/R)/R
def defect2 (R r z A k n h : ℝ) :=
  (k/R^2)^4*r2 z (R^2) (k/R^2*r) (A/R) n h/R^3

structure Arm (R r z A k : ℝ) : Prop where
  pos : 0<R
  test : Geometry z (R^2) (k/R^2*r) (A/R)

namespace Arm
variable {R z A k : ℝ} (j : Arm R r z A k)
include j

theorem potential :
    A⁻¹ = R⁻¹ + k*(r*z/R^3)+
      k^2*(r^2*(L2 z (R^2)/R^5))+k^3*(r^3*(L3 z (R^2)/R^7))+
      k^4*(r^4*(L4 z (R^2)/R^9))+k^5*(r^5*(L5 z (R^2)/R^11))+
      r^6*defect0 R r z A k := by
  have hp := j.pos
  have ha : A≠0 := by
    intro h; exact j.test.normal (by rw [h,zero_div])
  rw [show A⁻¹=(A/R)⁻¹/R by field_simp,j.test.base,series,defect0]
  field_simp

theorem tidal :
    k*r*(z-k*r)/A^3 = k*(r*z/R^3)+
      k^2*(2*r^2*(L2 z (R^2)/R^5))+k^3*(3*r^3*(L3 z (R^2)/R^7))+
      k^4*(4*r^4*(L4 z (R^2)/R^9))+k^5*(5*r^5*(L5 z (R^2)/R^11))+
      r^6*defect1 R r z A k := by
  have hp := j.pos
  have ha : A≠0 := by
    intro h; exact j.test.normal (by rw [h,zero_div])
  rw [show k*r*(z-k*r)/A^3=(z*(k/R^2*r)-R^2*(k/R^2*r)^2)/(A/R)^3/R by
    field_simp,j.test.radial,response,defect1]
  field_simp

theorem moving (n h : ℝ) :
    (k*r*n-h)/A^3 = -h/R^3 + k*(r*(R^2*n-3*z*h)/R^5)+
      k^2*(r^2*(V2 z (R^2) n h/R^7))+k^3*(r^3*(V3 z (R^2) n h/R^9))+
      r^4*defect2 R r z A k n h := by
  have hp := j.pos
  have ha : A≠0 := by
    intro h; exact j.test.normal (by rw [h,zero_div])
  rw [show (k*r*n-h)/A^3=(R^2*(k/R^2*r)*n-h)/(A/R)^3/R^3 by
    field_simp,j.test.moving,power,defect2]
  field_simp

end Arm

end Multipole

end Impact

end Tidal.LongRange

end ThreeBody.Space
