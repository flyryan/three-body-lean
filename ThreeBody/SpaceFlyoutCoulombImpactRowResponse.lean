module

public import ThreeBody.SpaceFlyoutCoulombImpactRowOddEnd
public import ThreeBody.SpaceFlyoutCoulombImpactSeriesBalance

/-! # Degree seventeen as a combination of angular rates -/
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
namespace ContactSeries
/-- Radial derivatives in physical time with the unit ray held fixed.
The velocity scale is the outer radius at impact. -/
def shift₂ (z p y : ℝ) := 3*z*y-p-5*L2 z 1*p
def shift₃ (z p y : ℝ) := (15*z^2-3)*y/2-3*z*p-7*L3 z 1*p
def shift₄ (z p y : ℝ) :=
  (35*z^3-15*z)*y/2+(-15*z^2+3)*p/2-9*L4 z 1*p

def response (Λ z p y a h w r : ℝ) :=
  Λ*(3/9163*a^2*h*shift₂ z p y+150/1309*a*h*w*shift₃ z p y+
    27/374*h*(w^2+r)*shift₄ z p y)

namespace Reduced
variable {m : Constants} {o : Initial} {v₀ : Rows} (l : Reduced m o v₀)
include l

set_option maxHeartbeats 1200000 in
theorem row17 {I Λ : ℝ} (hb : Balanced m I Λ) :
    signal I Λ v₀ 17=response Λ o.z (o.g₃/3) (o.f₃/3) o.a₂ m.pressure m.shift m.mix := by
  unfold Balanced at hb
  norm_num [signal,offset,l.c17,l.a13,response,shift₂,shift₃,shift₄,L2,L3,L4]
  linear_combination (6615*o.z^4*o.g₃*m.shift^2/1496+6615*o.z^4*o.g₃*m.mix/1496
      -735*o.z^3*o.f₃*m.shift^2/374-735*o.z^3*o.f₃*m.mix/374
      +855*o.z^3*o.g₃*o.a₂*m.shift/374-2565*o.z^2*o.f₃*o.a₂*m.shift/2618
      +1215*o.z^2*o.g₃*o.a₂^2/73304-2205*o.z^2*o.g₃*m.shift^2/748
      -2205*o.z^2*o.g₃*m.mix/748-243*o.z*o.f₃*o.a₂^2/36652
      +315*o.z*o.f₃*m.shift^2/374+315*o.z*o.f₃*m.mix/374
      -2565*o.z*o.g₃*o.a₂*m.shift/2618+513*o.f₃*o.a₂*m.shift/2618
      -243*o.g₃*o.a₂^2/73304+315*o.g₃*m.shift^2/1496+315*o.g₃*m.mix/1496) * hb

end Reduced

namespace Frame
variable {R : ℝ} (l : Frame M e D f τ d ℓ R X Y)
include l

theorem seventeenth :
    term (chart (inertiaAt M f) τ) 17=response (innerMass M*ℓ^2)
      (⟪jacobi M f τ,d⟫/R) (⟪jacobi M f τ,deriv (jacobi M f) τ⟫/R^2)
      (⟪deriv (jacobi M f) τ,d⟫/R) (9*instant M e f τ/(5*ℓ^2)) (M.G*M.m₁/R^3)
      ((left M-right M)*(ℓ/R)) (left M*right M*(ℓ/R)^2) := by
  rw [l.expansion,l.reduced.row17 l.balance,pressure_eq M l.positive l.distant]
  simp only [initial,Constants.shift,Constants.mix,constants]
  rw [show 3*⟪jacobi M f τ,deriv (jacobi M f) τ⟫/R^2/3=
      ⟪jacobi M f τ,deriv (jacobi M f) τ⟫/R^2 by ring,
    show 3*⟪deriv (jacobi M f) τ,d⟫/R/3=⟪deriv (jacobi M f) τ,d⟫/R by ring]

end Frame

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
