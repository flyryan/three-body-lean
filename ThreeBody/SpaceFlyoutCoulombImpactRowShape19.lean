module

public import ThreeBody.SpaceFlyoutCoulombImpactRowShape18
public import ThreeBody.SpaceFlyoutCoulombImpactRowNineteen3

/-! # The physical nineteenth coefficient -/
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
def Data.c19 (b : Data) :=
  b.Λ*(-4851*b.z^5*b.p*b.w^3*b.h/988-4851*b.z^5*b.p*b.w*b.r*b.h/494
    +2205*b.z^4*b.y*b.w^3*b.h/988+2205*b.z^4*b.y*b.w*b.r*b.h/494
    -101115*b.z^4*b.p*b.a*b.w^2*b.h/21736
    -101115*b.z^4*b.p*b.a*b.r*b.h/21736-549*b.z^4*b.p*b.h^2/3458
    +11235*b.z^3*b.y*b.a*b.w^2*b.h/5434+11235*b.z^3*b.y*b.a*b.r*b.h/5434
    +549*b.z^3*b.y*b.h^2/8645-8150*b.z^3*b.p*b.a^2*b.w*b.h/19019
    +2205*b.z^3*b.p*b.w^3*b.h/494+2205*b.z^3*b.p*b.w*b.r*b.h/247
    +24450*b.z^2*b.y*b.a^2*b.w*b.h/133133-735*b.z^2*b.y*b.w^3*b.h/494
    -735*b.z^2*b.y*b.w*b.r*b.h/247-36225*b.z^2*b.p^3*b.h/7904
    +12075*b.z^2*b.p*b.V*b.h/7904-5780*b.z^2*b.p*b.a^3*b.h/931931
    +33705*b.z^2*b.p*b.a*b.w^2*b.h/10868
    +33705*b.z^2*b.p*b.a*b.r*b.h/10868-1152*b.z^2*b.p*b.h^2/8645
    -9508*b.z^2*b.p*b.h*b.g/8645+12075*b.z*b.y*b.p^2*b.h/3952
    -1725*b.z*b.y*b.V*b.h/3952+2312*b.z*b.y*b.a^3*b.h/931931
    -4815*b.z*b.y*b.a*b.w^2*b.h/5434-4815*b.z*b.y*b.a*b.r*b.h/5434
    +288*b.z*b.y*b.h^2/8645+599*b.z*b.y*b.h*b.g/1729
    +24450*b.z*b.p*b.a^2*b.w*b.h/133133-735*b.z*b.p*b.w^3*b.h/988
    -735*b.z*b.p*b.w*b.r*b.h/494-1725*b.y^2*b.p*b.h/3952
    -4890*b.y*b.a^2*b.w*b.h/133133+105*b.y*b.w^3*b.h/988
    +105*b.y*b.w*b.r*b.h/494+4025*b.p^3*b.h/7904-1725*b.p*b.V*b.h/7904
    +1156*b.p*b.a^3*b.h/931931-4815*b.p*b.a*b.w^2*b.h/21736
    -4815*b.p*b.a*b.r*b.h/21736-225*b.p*b.h^2/3458+167*b.p*b.h*b.g/665)

namespace Reduced
variable {m : Constants} {o : Initial} {v₀ : Rows} (l : Reduced m o v₀)
include l

set_option maxRecDepth 4600 in
set_option maxHeartbeats 2800000 in
theorem row19 {I Λ : ℝ} (hb : Balanced m I Λ) :
    signal I Λ v₀ 19=(data I Λ m o).c19 := by
  unfold Balanced at hb
  norm_num [signal,offset,l.c19,l.a15,Data.c19,data]
  linear_combination (18711*o.z^5*o.g₃*m.shift^3/1976+18711*o.z^5*o.g₃*m.shift*m.mix/988
      -8505*o.z^4*o.f₃*m.shift^3/1976-8505*o.z^4*o.f₃*m.shift*m.mix/988
      +55755*o.z^4*o.g₃*o.a₂*m.shift^2/7904
      +55755*o.z^4*o.g₃*o.a₂*m.mix/7904+1377*o.z^4*o.g₃*m.pressure/13832
      -6195*o.z^3*o.f₃*o.a₂*m.shift^2/1976-6195*o.z^3*o.f₃*o.a₂*m.mix/1976
      -1377*o.z^3*o.f₃*m.pressure/34580
      +1035*o.z^3*o.g₃*o.a₂^2*m.shift/1976-8505*o.z^3*o.g₃*m.shift^3/988
      -8505*o.z^3*o.g₃*m.shift*m.mix/494
      -3105*o.z^2*o.f₃*o.a₂^2*m.shift/13832+2835*o.z^2*o.f₃*m.shift^3/988
      +2835*o.z^2*o.f₃*m.shift*m.mix/494+2205*o.z^2*o.g₃^3/7904
      -735*o.z^2*o.g₃*o.j₆/7904-165*o.z^2*o.g₃*o.a₂^3/27664
      -18585*o.z^2*o.g₃*o.a₂*m.shift^2/3952
      -18585*o.z^2*o.g₃*o.a₂*m.mix/3952+1269*o.z^2*o.g₃*m.pressure/8645
      +3924*o.z^2*o.g₃*m.g/8645-735*o.z*o.f₃*o.g₃^2/3952
      +105*o.z*o.f₃*o.j₆/3952+33*o.z*o.f₃*o.a₂^3/13832
      +2655*o.z*o.f₃*o.a₂*m.shift^2/1976+2655*o.z*o.f₃*o.a₂*m.mix/1976
      -1269*o.z*o.f₃*m.pressure/34580-288*o.z*o.f₃*m.g/1729
      -3105*o.z*o.g₃*o.a₂^2*m.shift/13832+2835*o.z*o.g₃*m.shift^3/1976
      +2835*o.z*o.g₃*m.shift*m.mix/988+105*o.f₃^2*o.g₃/3952
      +621*o.f₃*o.a₂^2*m.shift/13832-405*o.f₃*m.shift^3/1976
      -405*o.f₃*m.shift*m.mix/988-245*o.g₃^3/7904+105*o.g₃*o.j₆/7904
      +33*o.g₃*o.a₂^3/27664+2655*o.g₃*o.a₂*m.shift^2/7904
      +2655*o.g₃*o.a₂*m.mix/7904+783*o.g₃*m.pressure/13832
      -828*o.g₃*m.g/8645) * hb

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
