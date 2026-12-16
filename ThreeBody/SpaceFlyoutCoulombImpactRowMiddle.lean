module

public import ThreeBody.SpaceFlyoutCoulombImpactRowInput
public import ThreeBody.SpaceFlyoutCoulombImpactRowEven2

/-! # The two missing middle orders in the full scalar table -/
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
def Data.c15 (b : Data) :=
  b.I*(-b.p^3*b.g/4+3*b.p*b.V*b.g/20-2*b.p*b.g^2/15)+
  b.Λ*(-5*b.z^3*b.p*b.w*b.h/3+5*b.z^2*b.y*b.w*b.h/7-38*b.z^2*b.p*b.a*b.h/49
    +76*b.z*b.y*b.a*b.h/245+5*b.z*b.p*b.w*b.h/7-b.y*b.w*b.h/7
    +38*b.p*b.a*b.h/245)

namespace Reduced
variable {m : Constants} {o : Initial} {v₀ : Rows} (l : Reduced m o v₀)
include l

set_option maxHeartbeats 2800000 in
theorem row15 {I Λ : ℝ} (hb : Balanced m I Λ) :
    signal I Λ v₀ 15=(data I Λ m o).c15 := by
  unfold Balanced at hb
  norm_num [signal,offset,l.c15,l.a11,Data.c15,data]
  linear_combination (35*o.z^3*o.g₃*m.shift/18-5*o.z^2*o.f₃*m.shift/6+7*o.z^2*o.g₃*o.a₂/12
      -7*o.z*o.f₃*o.a₂/30-5*o.z*o.g₃*m.shift/6+o.f₃*m.shift/6
      -7*o.g₃*o.a₂/60) * hb

end Reduced

def Data.c16 (b : Data) :=
  b.Λ*(1323*b.z^5*b.w^3*b.h/2080+1323*b.z^5*b.w*b.r*b.h/1040
    +315*b.z^4*b.a*b.w^2*b.h/416+315*b.z^4*b.a*b.r*b.h/416
    +873*b.z^4*b.h^2/20384+675*b.z^3*b.a^2*b.w*b.h/8008
    -147*b.z^3*b.w^3*b.h/208-147*b.z^3*b.w*b.r*b.h/104
    +4599*b.z^2*b.p^2*b.h/2080-657*b.z^2*b.V*b.h/2080
    +113*b.z^2*b.a^3*b.h/12012-135*b.z^2*b.a*b.w^2*b.h/208
    -135*b.z^2*b.a*b.r*b.h/208+159*b.z^2*b.h^2/6370
    +8721*b.z^2*b.h*b.g/36400-657*b.z*b.y*b.p*b.h/520
    -405*b.z*b.a^2*b.w*b.h/8008+63*b.z*b.w^3*b.h/416
    +63*b.z*b.w*b.r*b.h/208+657*b.y^2*b.h/5200-657*b.p^2*b.h/2080
    +657*b.V*b.h/10400+757195*b.a^6/254270016-113*b.a^3*b.h/36036
    +27*b.a*b.w^2*b.h/416+27*b.a*b.r*b.h/416+47*b.h^2/2080
    -2907*b.h*b.g/36400)

namespace Reduced
variable {m : Constants} {o : Initial} {v₀ : Rows} (l : Reduced m o v₀)
include l

set_option maxRecDepth 4600 in
set_option maxHeartbeats 2800000 in
theorem row16 {I Λ : ℝ} (hb : Balanced m I Λ) :
    signal I Λ v₀ 16=(data I Λ m o).c16 := by
  unfold Balanced at hb
  norm_num [signal,offset,l.c16,l.a12,Data.c16,data]
  linear_combination (-1701*o.z^5*m.shift^3/416-1701*o.z^5*m.shift*m.mix/208
      -1575*o.z^4*o.a₂*m.shift^2/416-1575*o.z^4*o.a₂*m.mix/416
      -243*o.z^4*m.pressure/2912-135*o.z^3*o.a₂^2*m.shift/364
      +945*o.z^3*m.shift^3/208+945*o.z^3*m.shift*m.mix/104
      -189*o.z^2*o.g₃^2/416+27*o.z^2*o.j₆/416+9*o.z^2*o.a₂^3/1456
      +675*o.z^2*o.a₂*m.shift^2/208+675*o.z^2*o.a₂*m.mix/208
      -81*o.z^2*m.pressure/728-2187*o.z^2*m.g/7280+27*o.z*o.f₃*o.g₃/104
      +81*o.z*o.a₂^2*m.shift/364-405*o.z*m.shift^3/416
      -405*o.z*m.shift*m.mix/208-27*o.f₃^2/1040+27*o.g₃^2/416-27*o.j₆/2080
      -3*o.a₂^3/1456-135*o.a₂*m.shift^2/416-135*o.a₂*m.mix/416
      -27*m.pressure/416+729*m.g/7280) * hb

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
