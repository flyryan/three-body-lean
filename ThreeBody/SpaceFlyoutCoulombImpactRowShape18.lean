module

public import ThreeBody.SpaceFlyoutCoulombImpactRowMiddle
public import ThreeBody.SpaceFlyoutCoulombImpactRowEighteen3

/-! # The physical eighteenth coefficient -/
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
def Data.c18 (b : Data) :=
  b.I*(7*b.p^4*b.g/24-b.p^2*b.V*b.g/4+5*b.p^2*b.g^2/24+b.V^2*b.g/40
    -17*b.V*b.g^2/360+b.g^3/45)+
  b.Λ*(77*b.z^6*b.w^4*b.h/85+231*b.z^6*b.w^2*b.r*b.h/85+77*b.z^6*b.r^2*b.h/85
    +441*b.z^5*b.a*b.w^3*b.h/340+441*b.z^5*b.a*b.w*b.r*b.h/170
    +267*b.z^5*b.w*b.h^2/2618+545*b.z^4*b.a^2*b.w^2*b.h/1768
    +545*b.z^4*b.a^2*b.r*b.h/1768-639*b.z^4*b.a*b.h^2/36652
    -21*b.z^4*b.w^4*b.h/17-63*b.z^4*b.w^2*b.r*b.h/17
    -21*b.z^4*b.r^2*b.h/17+693*b.z^3*b.p^2*b.w*b.h/136
    -77*b.z^3*b.V*b.w*b.h/136-1075*b.z^3*b.a^3*b.w*b.h/306306
    -49*b.z^3*b.a*b.w^3*b.h/34-49*b.z^3*b.a*b.w*b.r*b.h/17
    +47*b.z^3*b.w*b.h^2/1309+58*b.z^3*b.w*b.h*b.g/153
    -231*b.z^2*b.y*b.p*b.w*b.h/68+1211*b.z^2*b.p^2*b.a*b.h/680
    -173*b.z^2*b.V*b.a*b.h/680-3721*b.z^2*b.a^4*b.h/476476
    -1635*b.z^2*b.a^2*b.w^2*b.h/6188-1635*b.z^2*b.a^2*b.r*b.h/6188
    +2232*b.z^2*b.a*b.h^2/45815+151*b.z^2*b.a*b.h*b.g/850
    +7*b.z^2*b.w^4*b.h/17+21*b.z^2*b.w^2*b.r*b.h/17+7*b.z^2*b.r^2*b.h/17
    +33*b.z*b.y^2*b.w*b.h/68-173*b.z*b.y*b.p*b.a*b.h/170
    -231*b.z*b.p^2*b.w*b.h/136+33*b.z*b.V*b.w*b.h/136
    +215*b.z*b.a^3*b.w*b.h/102102+21*b.z*b.a*b.w^3*b.h/68
    +21*b.z*b.a*b.w*b.r*b.h/34+267*b.z*b.w*b.h^2/13090
    -58*b.z*b.w*b.h*b.g/255+173*b.y^2*b.a*b.h/1700+33*b.y*b.p*b.w*b.h/68
    -173*b.p^2*b.a*b.h/680+173*b.V*b.a*b.h/3400-33227*b.a^7/17153136
    +3721*b.a^4*b.h/1429428+327*b.a^2*b.w^2*b.h/12376
    +327*b.a^2*b.r*b.h/12376+39*b.a*b.h^2/3740-151*b.a*b.h*b.g/2550
    -b.w^4*b.h/51-b.w^2*b.r*b.h/17-b.r^2*b.h/51)

namespace Reduced
variable {m : Constants} {o : Initial} {v₀ : Rows} (l : Reduced m o v₀)
include l

set_option maxRecDepth 4600 in
set_option maxHeartbeats 2800000 in
theorem row18 {I Λ : ℝ} (hb : Balanced m I Λ) :
    signal I Λ v₀ 18=(data I Λ m o).c18 := by
  unfold Balanced at hb
  norm_num [signal,offset,l.c18,l.a14,Data.c18,data]
  linear_combination (-539*o.z^6*m.shift^4/80-1617*o.z^6*m.shift^2*m.mix/80-539*o.z^6*m.mix^2/80
      -63*o.z^5*o.a₂*m.shift^3/8-63*o.z^5*o.a₂*m.shift*m.mix/4
      -327*o.z^5*m.shift*m.pressure/1232-25*o.z^4*o.a₂^2*m.shift^2/16
      -25*o.z^4*o.a₂^2*m.mix/16+9*o.z^4*o.a₂*m.pressure/616
      +147*o.z^4*m.shift^4/16+441*o.z^4*m.shift^2*m.mix/16
      +147*o.z^4*m.mix^2/16-7*o.z^3*o.g₃^2*m.shift/4
      +7*o.z^3*o.j₆*m.shift/36+5*o.z^3*o.a₂^3*m.shift/126
      +35*o.z^3*o.a₂*m.shift^3/4+35*o.z^3*o.a₂*m.shift*m.mix/2
      -151*o.z^3*m.shift*m.pressure/616-17*o.z^3*m.shift*m.g/18
      +7*o.z^2*o.f₃*o.g₃*m.shift/6-7*o.z^2*o.g₃^2*o.a₂/18
      +o.z^2*o.j₆*o.a₂/18-43*o.z^2*o.a₂^4/17248
      +75*o.z^2*o.a₂^2*m.shift^2/56+75*o.z^2*o.a₂^2*m.mix/56
      -9*o.z^2*o.a₂*m.pressure/77-11*o.z^2*o.a₂*m.g/40
      -49*o.z^2*m.shift^4/16-147*o.z^2*m.shift^2*m.mix/16
      -49*o.z^2*m.mix^2/16-o.z*o.f₃^2*m.shift/6+2*o.z*o.f₃*o.g₃*o.a₂/9
      +7*o.z*o.g₃^2*m.shift/12-o.z*o.j₆*m.shift/12-o.z*o.a₂^3*m.shift/42
      -15*o.z*o.a₂*m.shift^3/8-15*o.z*o.a₂*m.shift*m.mix/4
      -327*o.z*m.shift*m.pressure/6160+17*o.z*m.shift*m.g/30
      -o.f₃^2*o.a₂/45-o.f₃*o.g₃*m.shift/6+o.g₃^2*o.a₂/18-o.j₆*o.a₂/90
      +43*o.a₂^4/51744-15*o.a₂^2*m.shift^2/112-15*o.a₂^2*m.mix/112
      -3*o.a₂*m.pressure/88+11*o.a₂*m.g/120+7*m.shift^4/48
      +7*m.shift^2*m.mix/16+7*m.mix^2/48) * hb

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
