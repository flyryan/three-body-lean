module

public import ThreeBody.SpaceFlyoutCoulombImpactTiltLower

/-! # Two remaining differences at the oblique impact -/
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
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3600 in
lemma order18 (Λ z V a g h : ℝ) (hz : 3*z^2=1) :
    (slender Λ z V a g h).c18-(wide Λ z V a g h).c18=
      Λ*h*((915516*V-2669760*h-77175)*a-589680*h+82810)/13494600 := by
  norm_num [slender,wide,Data.c18]
  linear_combination Λ*(1001*z^8*h/680+441*z^6*a*h/340-91*z^6*h/60+545*z^4*a^2*h/3536-637*z^4*a*h/544
      -267*z^4*h^2/2618+13013*z^4*h/97920-1635*z^2*a^2*h/12376
      +426*z^2*a*h^2/9163+161*z^2*a*h/1632-183*z^2*h^2/2618+7969*z^2*h/146880
      -151*g*a*h/1275+3721*a^4*h/714714+327*a^2*h/24752+173*a*V*h/1020
      -5242*a*h^2/45815-7*a*h/1224-26*h^2/595+3653*h/881280) * hz

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3600 in
lemma order20 (Λ z V a g h : ℝ) (hz : 3*z^2=1) :
    (slender Λ z V a g h).c20-(wide Λ z V a g h).c20=
      Λ*h*(6225912*V*a^2+39382080*a^2*h-21034475*a^2-271820640*a*h+89269180*a-
        39218256*g+160294680*h+47822775)/5849659200 := by
  norm_num [slender,wide,Data.c20]
  linear_combination Λ*(34749*z^10*h/10336+189189*z^8*a*h/51680-1677753*z^8*h/413440
      +42147*z^6*a^2*h/51680-5733*z^6*a*h/1520+56187*z^6*h/87040
      +35775*z^4*g*h/113696+1725*z^4*a^3*h/268736-60879*z^4*a^2*h/82688
      +26343*z^4*a*h^2/4064632+273273*z^4*a*h/826880-10449*z^4*V*h/20672
      -45711*z^4*h^2/568480+37683*z^4*h/165376-7862913*z^2*g*h/27855520
      -5175*z^2*a^3*h/940576-24168369*z^2*a^2*h^2/697084388
      +5129*z^2*a^2*h/82688-582429*z^2*a*h^2/4064632+55783*z^2*a*h/413440
      +3483*z^2*V*h/10336-134649*z^2*h^2/3979360+177*z^2*h/19456
      -67131*g*a^2*h/34819400+484137*g*h/17409700-9351541*a^5*h/2240628390
      +1035*a^3*h/1881152+3369*a^2*V*h/1266160+52013193*a^2*h^2/3485421940
      -223*a^2*h/62016-1651*a*h^2/35530+25571*a*h/2480640-3483*V*h/144704
      -8199*h^2/497420+169*h/20672) * hz

end Tilted

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
