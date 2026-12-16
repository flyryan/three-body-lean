module

public import ThreeBody.SpaceFlyoutCoulombImpactRowThirteen
public import ThreeBody.SpaceFlyoutCoulombImpactSeriesBalance

/-! # Fourteen orders of the normalized size record -/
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
def second (h z : ℝ) := h*(3*z^2-1)
def third (h w z : ℝ) := h*w*(5*z^3-3*z)
def fourth (h w r z : ℝ) := h*(w^2+r)*(35*z^4-30*z^2+3)

/-- Inertia coefficients in physical units. In this order the arguments
are the inertia and cusp, angle cosine, two normalized velocity components,
normalized speed squared, scaled pair energy, total and spectator gravity
divided by radius cubed, mass difference times length ratio, and the
fraction product times squared length ratio. -/
structure Readout (J : Coeff) (I Λ z p y V a g h w r : ℝ) : Prop where
  row0 : J 0=I
  row1 : J 1=0
  row2 : J 2=0
  row3 : J 3=2*I*p
  row4 : J 4=Λ
  row5 : J 5=0
  row6 : J 6=I*(V-g)+Λ*a
  row7 : J 7=0
  row8 : J 8=Λ*a^2/28
  row9 : J 9= -I*g*p/3
  row10 : J 10=Λ*(-a^3/63+4*second h z/35)
  row11 : J 11=0
  row12 : J 12=I*g/12*(g-V+3*p^2)+
    Λ*(215*a^4/25872+a*second h z/11+5*third h w z/66)
  row13 : J 13= -18*Λ*h*(5*p*z^2-p-2*z*y)/91
  row14 : J 14=Λ*(-1213*a^5/252252-2*a^2*second h z/637+
    90*a*third h w z/1001+27*fourth h w r z/2002)

namespace Reduced
variable {m : Constants} {o : Initial} {v₀ : Rows} (l : Reduced m o v₀)
include l

set_option maxHeartbeats 1250000 in
theorem readings {I Λ : ℝ} (hb : Balanced m I Λ) :
    Readout (signal I Λ v₀) I Λ o.z (o.g₃/3) (o.f₃/3) (o.j₆/9)
      o.a₂ m.g m.pressure m.shift m.mix := by
  unfold Balanced at hb
  constructor
  · norm_num [signal,offset,l.c₀]
  · norm_num [signal,offset,l.c1]
  · norm_num [signal,offset,l.c2]
  · norm_num [signal,offset,l.c3]
    ring
  · norm_num [signal,offset,l.c4,l.a₀]
  · norm_num [signal,offset,l.c5,l.a1]
  · norm_num [signal,offset,l.c6,l.a₂]
  · norm_num [signal,offset,l.c7,l.a3]
  · norm_num [signal,offset,l.c8,l.a4]
    ring
  · norm_num [signal,offset,l.c9,l.a5]
    ring
  · norm_num [signal,offset,l.c10,l.a6,second,third,fourth]
    linear_combination (-81*o.z^2/70+27/70) * hb
  · norm_num [signal,offset,l.c11,l.a7]
  · norm_num [signal,offset,l.c12,l.a8,second,third,fourth]
    linear_combination (-5*o.z^3*m.shift/3-3*o.z^2*o.a₂/4+o.z*m.shift+o.a₂/4) * hb
  · norm_num [signal,offset,l.c13,l.a9]
    linear_combination (135*o.z^2*o.g₃/182-27*o.z*o.f₃/91-27*o.g₃/182) * hb
  · norm_num [signal,offset,l.c14,l.a10,second,third,fourth]
    linear_combination (-225*o.z^4*m.shift^2/88-225*o.z^4*m.mix/88-135*o.z^3*o.a₂*m.shift/77
      -81*o.z^2*o.a₂^2/4312+675*o.z^2*m.shift^2/308+675*o.z^2*m.mix/308
      +81*o.z*o.a₂*m.shift/77+27*o.a₂^2/4312-135*m.shift^2/616
      -135*m.mix/616) * hb

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
