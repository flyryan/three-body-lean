module

public import ThreeBody.SpaceFlyoutCoulombImpactRowMap

/-! # A common oblique contact with different mass ratios -/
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
namespace Tilted
/-- A common angle and velocity, different weights on the two exterior
forces. All polynomial equalities below use just the angle 3z² = 1. -/
def slender (Λ z V a g h : ℝ) : Data :=
  ⟨1,Λ,z,0,0,V,a,g,h,3*z/2,1/16⟩

def wide (Λ z V a g h : ℝ) : Data :=
  ⟨1,Λ,z,0,0,V,a,g,3*h,z/2,3/16⟩

lemma order10 (Λ z V a g h : ℝ) (hz : 3*z^2=1) :
    (slender Λ z V a g h).c10=(wide Λ z V a g h).c10 := by
  simp only [slender,wide,Data.c10,second]
  linear_combination Λ*(-8*h/35) * hz

lemma order12 (Λ z V a g h : ℝ) (hz : 3*z^2=1) :
    (slender Λ z V a g h).c12=(wide Λ z V a g h).c12 := by
  simp only [slender,wide,Data.c12,second,third]
  linear_combination Λ*(-2*a*h/11) * hz

lemma order14 (Λ z V a g h : ℝ) (hz : 3*z^2=1) :
    (slender Λ z V a g h).c14=(wide Λ z V a g h).c14 := by
  simp only [slender,wide,Data.c14,second,third,fourth]
  linear_combination Λ*(135*z^4*h/572-405*z^2*h/2002+4*a^2*h/637+81*h/4004) * hz

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3600 in
lemma order16 (Λ z V a g h : ℝ) (hz : 3*z^2=1) :
    (slender Λ z V a g h).c16-(wide Λ z V a g h).c16=
      Λ*h*(257544*V-872640*h-8575)/3057600 := by
  norm_num [slender,wide,Data.c16]
  linear_combination Λ*(1323*z^6*h/2080+315*z^4*a*h/832-147*z^4*h/256-135*z^2*a*h/416-291*z^2*h^2/2548
      +161*z^2*h/3328-2907*g*h/18200-113*a^3*h/18018+27*a*h/832+219*V*h/1040
      -1333*h^2/12740-7*h/2496) * hz

end Tilted

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
