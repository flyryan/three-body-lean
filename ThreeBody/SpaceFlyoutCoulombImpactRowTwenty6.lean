module

public import ThreeBody.SpaceFlyoutCoulombImpactRowTwenty5

/-! # Higher coefficients of the signed contact signal -/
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
namespace Reduced
variable {m : Constants} {o : Initial} {v₀ : Rows} (l : Reduced m o v₀)
include l
set_option maxRecDepth 3600 in
set_option maxHeartbeats 2400000 in
lemma c20 : v₀.c 20 =
    -3861*o.z^7*m.shift^5*m.mix*m.g/340-3861*o.z^7*m.shift^3*m.mix^2*m.g/85
      -11583*o.z^7*m.shift*m.mix^3*m.g/340
      -43659*o.z^6*o.a₂*m.shift^4*m.mix*m.g/2720
      -130977*o.z^6*o.a₂*m.shift^2*m.mix^2*m.g/2720
      -43659*o.z^6*o.a₂*m.mix^3*m.g/2720
      -261009*o.z^6*m.shift^2*m.mix*m.pressure*m.g/388960
      -208359*o.z^6*m.mix^2*m.pressure*m.g/388960
      -2673*o.z^5*o.a₂^2*m.shift^3*m.mix*m.g/544
      -2673*o.z^5*o.a₂^2*m.shift*m.mix^2*m.g/272
      -23571*o.z^5*o.a₂*m.shift*m.mix*m.pressure*m.g/544544
      +6237*o.z^5*m.shift^5*m.mix*m.g/340
      +6237*o.z^5*m.shift^3*m.mix^2*m.g/85
      +18711*o.z^5*m.shift*m.mix^3*m.g/340
      -2871*o.z^4*o.g₃^2*m.shift^2*m.mix*m.g/544
      -2871*o.z^4*o.g₃^2*m.mix^2*m.g/544
      +261*o.z^4*o.j₆*m.shift^2*m.mix*m.g/544
      +261*o.z^4*o.j₆*m.mix^2*m.g/544
      -25*o.z^4*o.a₂^3*m.shift^2*m.mix*m.g/544
      -25*o.z^4*o.a₂^3*m.mix^2*m.g/544
      -14823*o.z^4*o.a₂^2*m.mix*m.pressure*m.g/3811808
      +11907*o.z^4*o.a₂*m.shift^4*m.mix*m.g/544
      +35721*o.z^4*o.a₂*m.shift^2*m.mix^2*m.g/544
      +11907*o.z^4*o.a₂*m.mix^3*m.g/544
      -200997*o.z^4*m.shift^2*m.mix*m.pressure*m.g/544544
      -6975*o.z^4*m.shift^2*m.mix*m.g^2/2992
      -127287*o.z^4*m.mix^2*m.pressure*m.g/544544
      -449271*o.z^4*m.mix^2*m.g^2/183260
      +261*o.z^3*o.f₃*o.g₃*m.shift^2*m.mix*m.g/68
      +261*o.z^3*o.f₃*o.g₃*m.mix^2*m.g/68
      -297*o.z^3*o.g₃^2*o.a₂*m.shift*m.mix*m.g/136
      +33*o.z^3*o.j₆*o.a₂*m.shift*m.mix*m.g/136
      -345*o.z^3*o.a₂^4*m.shift*m.mix*m.g/36652
      +1485*o.z^3*o.a₂^2*m.shift^3*m.mix*m.g/272
      +1485*o.z^3*o.a₂^2*m.shift*m.mix^2*m.g/136
      -126171*o.z^3*o.a₂*m.shift*m.mix*m.pressure*m.g/272272
      -6291*o.z^3*o.a₂*m.shift*m.mix*m.g^2/5236
      -567*o.z^3*m.shift^5*m.mix*m.g/68-567*o.z^3*m.shift^3*m.mix^2*m.g/17
      -1701*o.z^3*m.shift*m.mix^3*m.g/68
      -87*o.z^2*o.f₃^2*m.shift^2*m.mix*m.g/136
      -87*o.z^2*o.f₃^2*m.mix^2*m.g/136
      +99*o.z^2*o.f₃*o.g₃*o.a₂*m.shift*m.mix*m.g/68
      -45*o.z^2*o.g₃^2*o.a₂^2*m.mix*m.g/3808
      +783*o.z^2*o.g₃^2*m.shift^2*m.mix*m.g/272
      +783*o.z^2*o.g₃^2*m.mix^2*m.g/272
      +45*o.z^2*o.j₆*o.a₂^2*m.mix*m.g/26656
      -87*o.z^2*o.j₆*m.shift^2*m.mix*m.g/272-87*o.z^2*o.j₆*m.mix^2*m.g/272
      +10917*o.z^2*o.a₂^5*m.mix*m.g/9529520
      +75*o.z^2*o.a₂^3*m.shift^2*m.mix*m.g/1904
      +75*o.z^2*o.a₂^3*m.mix^2*m.g/1904
      +2997*o.z^2*o.a₂^2*m.mix*m.pressure*m.g/952952
      -3159*o.z^2*o.a₂^2*m.mix*m.g^2/366520
      -3969*o.z^2*o.a₂*m.shift^4*m.mix*m.g/544
      -11907*o.z^2*o.a₂*m.shift^2*m.mix^2*m.g/544
      -3969*o.z^2*o.a₂*m.mix^3*m.g/544
      +3375*o.z^2*m.shift^2*m.mix*m.pressure*m.g/41888
      +20925*o.z^2*m.shift^2*m.mix*m.g^2/10472
      +2133*o.z^2*m.mix^2*m.pressure*m.g/209440
      +937521*o.z^2*m.mix^2*m.g^2/458150
      -99*o.z*o.f₃^2*o.a₂*m.shift*m.mix*m.g/476
      +45*o.z*o.f₃*o.g₃*o.a₂^2*m.mix*m.g/6664
      -87*o.z*o.f₃*o.g₃*m.shift^2*m.mix*m.g/68
      -87*o.z*o.f₃*o.g₃*m.mix^2*m.g/68
      +99*o.z*o.g₃^2*o.a₂*m.shift*m.mix*m.g/136
      -99*o.z*o.j₆*o.a₂*m.shift*m.mix*m.g/952
      +207*o.z*o.a₂^4*m.shift*m.mix*m.g/36652
      -4455*o.z*o.a₂^2*m.shift^3*m.mix*m.g/3808
      -4455*o.z*o.a₂^2*m.shift*m.mix^2*m.g/1904
      -23571*o.z*o.a₂*m.shift*m.mix*m.pressure*m.g/2722720
      +18873*o.z*o.a₂*m.shift*m.mix*m.g^2/26180
      +63*o.z*m.shift^5*m.mix*m.g/68+63*o.z*m.shift^3*m.mix^2*m.g/17
      +189*o.z*m.shift*m.mix^3*m.g/68-9*o.f₃^2*o.a₂^2*m.mix*m.g/13328
      +87*o.f₃^2*m.shift^2*m.mix*m.g/952+87*o.f₃^2*m.mix^2*m.g/952
      -99*o.f₃*o.g₃*o.a₂*m.shift*m.mix*m.g/476
      +45*o.g₃^2*o.a₂^2*m.mix*m.g/26656-87*o.g₃^2*m.shift^2*m.mix*m.g/544
      -87*o.g₃^2*m.mix^2*m.g/544-9*o.j₆*o.a₂^2*m.mix*m.g/26656
      +87*o.j₆*m.shift^2*m.mix*m.g/3808+87*o.j₆*m.mix^2*m.g/3808
      -3639*o.a₂^5*m.mix*m.g/9529520-15*o.a₂^3*m.shift^2*m.mix*m.g/3808
      -15*o.a₂^3*m.mix^2*m.g/3808-135*o.a₂^2*m.mix*m.pressure*m.g/544544
      +1053*o.a₂^2*m.mix*m.g^2/366520+189*o.a₂*m.shift^4*m.mix*m.g/544
      +567*o.a₂*m.shift^2*m.mix^2*m.g/544+189*o.a₂*m.mix^3*m.g/544
      +2133*m.shift^2*m.mix*m.pressure*m.g/35360
      -4185*m.shift^2*m.mix*m.g^2/20944+4239*m.mix^2*m.pressure*m.g/35360
      -102573*m.mix^2*m.g^2/458150 := by
  rw [l.c_step (by decide)]
  norm_num [l.g20]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
