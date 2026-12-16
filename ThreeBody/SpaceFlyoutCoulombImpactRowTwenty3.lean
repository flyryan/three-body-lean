module

public import ThreeBody.SpaceFlyoutCoulombImpactRowTwenty2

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
lemma tiltF16 : v₀.tiltF m 16 =
    27027*o.z^6*m.shift^5*m.pressure/16
      +27027*o.z^6*m.shift^3*m.mix*m.pressure/4
      +81081*o.z^6*m.shift*m.mix^2*m.pressure/16
      +31185*o.z^5*o.a₂*m.shift^4*m.pressure/16
      +93555*o.z^5*o.a₂*m.shift^2*m.mix*m.pressure/16
      +31185*o.z^5*o.a₂*m.mix^2*m.pressure/16
      +73629*o.z^5*m.shift^2*m.pressure^2/1144
      +120933*o.z^5*m.mix*m.pressure^2/2288
      +6075*o.z^4*o.a₂^2*m.shift^3*m.pressure/16
      +6075*o.z^4*o.a₂^2*m.shift*m.mix*m.pressure/8
      -147825*o.z^4*o.a₂*m.shift*m.pressure^2/32032
      -31185*o.z^4*m.shift^5*m.pressure/16
      -31185*o.z^4*m.shift^3*m.mix*m.pressure/4
      -93555*o.z^4*m.shift*m.mix^2*m.pressure/16
      +3465*o.z^3*o.g₃^2*m.shift^2*m.pressure/4
      +3465*o.z^3*o.g₃^2*m.mix*m.pressure/4
      -315*o.z^3*o.j₆*m.shift^2*m.pressure/4
      -315*o.z^3*o.j₆*m.mix*m.pressure/4
      -75*o.z^3*o.a₂^3*m.shift^2*m.pressure/8
      -75*o.z^3*o.a₂^3*m.mix*m.pressure/8
      +88695*o.z^3*o.a₂^2*m.pressure^2/56056
      -14175*o.z^3*o.a₂*m.shift^4*m.pressure/8
      -42525*o.z^3*o.a₂*m.shift^2*m.mix*m.pressure/8
      -14175*o.z^3*o.a₂*m.mix^2*m.pressure/8
      +555525*o.z^3*m.shift^2*m.pressure^2/4004
      +945*o.z^3*m.shift^2*m.pressure*m.g/2
      +779355*o.z^3*m.mix*m.pressure^2/8008
      +3672*o.z^3*m.mix*m.pressure*m.g/7
      -945*o.z^2*o.f₃*o.g₃*m.shift^2*m.pressure/2
      -945*o.z^2*o.f₃*o.g₃*m.mix*m.pressure/2
      +945*o.z^2*o.g₃^2*o.a₂*m.shift*m.pressure/4
      -105*o.z^2*o.j₆*o.a₂*m.shift*m.pressure/4
      +9675*o.z^2*o.a₂^4*m.shift*m.pressure/17248
      -2025*o.z^2*o.a₂^2*m.shift^3*m.pressure/8
      -2025*o.z^2*o.a₂^2*m.shift*m.mix*m.pressure/4
      +747225*o.z^2*o.a₂*m.shift*m.pressure^2/16016
      +675*o.z^2*o.a₂*m.shift*m.pressure*m.g/4
      +8505*o.z^2*m.shift^5*m.pressure/16
      +8505*o.z^2*m.shift^3*m.mix*m.pressure/4
      +25515*o.z^2*m.shift*m.mix^2*m.pressure/16
      +105*o.z*o.f₃^2*m.shift^2*m.pressure/2
      +105*o.z*o.f₃^2*m.mix*m.pressure/2
      -105*o.z*o.f₃*o.g₃*o.a₂*m.shift*m.pressure
      -45*o.z*o.g₃^2*o.a₂^2*m.pressure/8
      -945*o.z*o.g₃^2*m.shift^2*m.pressure/4
      -945*o.z*o.g₃^2*m.mix*m.pressure/4+45*o.z*o.j₆*o.a₂^2*m.pressure/56
      +105*o.z*o.j₆*m.shift^2*m.pressure/4+105*o.z*o.j₆*m.mix*m.pressure/4
      +88911*o.z*o.a₂^5*m.pressure/224224
      +225*o.z*o.a₂^3*m.shift^2*m.pressure/56
      +225*o.z*o.a₂^3*m.mix*m.pressure/56
      -71685*o.z*o.a₂^2*m.pressure^2/56056-81*o.z*o.a₂^2*m.pressure*m.g/14
      +4725*o.z*o.a₂*m.shift^4*m.pressure/16
      +14175*o.z*o.a₂*m.shift^2*m.mix*m.pressure/16
      +4725*o.z*o.a₂*m.mix^2*m.pressure/16
      -10611*o.z*m.shift^2*m.pressure^2/728
      -405*o.z*m.shift^2*m.pressure*m.g/2
      -93393*o.z*m.mix*m.pressure^2/16016-7452*o.z*m.mix*m.pressure*m.g/35
      +15*o.f₃^2*o.a₂*m.shift*m.pressure/2
      +45*o.f₃*o.g₃*o.a₂^2*m.pressure/28
      +105*o.f₃*o.g₃*m.shift^2*m.pressure/2
      +105*o.f₃*o.g₃*m.mix*m.pressure/2
      -105*o.g₃^2*o.a₂*m.shift*m.pressure/4
      +15*o.j₆*o.a₂*m.shift*m.pressure/4
      -1935*o.a₂^4*m.shift*m.pressure/17248
      +2025*o.a₂^2*m.shift^3*m.pressure/112
      +2025*o.a₂^2*m.shift*m.mix*m.pressure/56
      +405*o.a₂*m.shift*m.pressure^2/352-135*o.a₂*m.shift*m.pressure*m.g/4
      -315*m.shift^5*m.pressure/16-315*m.shift^3*m.mix*m.pressure/4
      -945*m.shift*m.mix^2*m.pressure/16 := by
  rw [l.tilt_step]
  norm_num [offset,l.drift12]
  ring

set_option maxRecDepth 3600 in
set_option maxHeartbeats 2400000 in
lemma h16 : v₀.h 16 =
    14553*o.z^6*o.a₂*m.shift^4*m.pressure/136
      +43659*o.z^6*o.a₂*m.shift^2*m.mix*m.pressure/136
      +14553*o.z^6*o.a₂*m.mix^2*m.pressure/136
      +459765*o.z^6*m.shift^2*m.pressure^2/12584
      +29565*o.z^6*m.mix*m.pressure^2/1144
      +48303*o.z^5*o.a₂^2*m.shift^3*m.pressure/680
      +48303*o.z^5*o.a₂^2*m.shift*m.mix*m.pressure/340
      -5283945*o.z^5*o.a₂*m.shift*m.pressure^2/1497496
      +3975*o.z^4*o.a₂^3*m.shift^2*m.pressure/1768
      +3975*o.z^4*o.a₂^3*m.mix*m.pressure/1768
      +279748089*o.z^4*o.a₂^2*m.pressure^2/73377304
      -19845*o.z^4*o.a₂*m.shift^4*m.pressure/136
      -59535*o.z^4*o.a₂*m.shift^2*m.mix*m.pressure/136
      -19845*o.z^4*o.a₂*m.mix^2*m.pressure/136
      -532755*o.z^4*m.shift^2*m.pressure^2/88088
      -35775*o.z^4*m.mix*m.pressure^2/8008
      +2205*o.z^3*o.g₃^2*o.a₂*m.shift*m.pressure/68
      -245*o.z^3*o.j₆*o.a₂*m.shift*m.pressure/68
      -211195*o.z^3*o.a₂^4*m.shift*m.pressure/187187
      -5367*o.z^3*o.a₂^2*m.shift^3*m.pressure/68
      -5367*o.z^3*o.a₂^2*m.shift*m.mix*m.pressure/34
      +20616831*o.z^3*o.a₂*m.shift*m.pressure^2/748748
      +315*o.z^3*o.a₂*m.shift*m.pressure*m.g/17
      -735*o.z^2*o.f₃*o.g₃*o.a₂*m.shift*m.pressure/34
      -97*o.z^2*o.g₃^2*o.a₂^2*m.pressure/340
      +97*o.z^2*o.j₆*o.a₂^2*m.pressure/2380
      +30573401*o.z^2*o.a₂^5*m.pressure/15723708
      -11925*o.z^2*o.a₂^3*m.shift^2*m.pressure/6188
      -11925*o.z^2*o.a₂^3*m.mix*m.pressure/6188
      -266496819*o.z^2*o.a₂^2*m.pressure^2/91721630
      -2619*o.z^2*o.a₂^2*m.pressure*m.g/11900
      +6615*o.z^2*o.a₂*m.shift^4*m.pressure/136
      +19845*o.z^2*o.a₂*m.shift^2*m.mix*m.pressure/136
      +6615*o.z^2*o.a₂*m.mix^2*m.pressure/136
      +17865*o.z^2*m.shift^2*m.pressure^2/6776
      +2025*o.z^2*m.mix*m.pressure^2/616
      +105*o.z*o.f₃^2*o.a₂*m.shift*m.pressure/34
      +97*o.z*o.f₃*o.g₃*o.a₂^2*m.pressure/595
      -735*o.z*o.g₃^2*o.a₂*m.shift*m.pressure/68
      +105*o.z*o.j₆*o.a₂*m.shift*m.pressure/68
      +126717*o.z*o.a₂^4*m.shift*m.pressure/187187
      +16101*o.z*o.a₂^2*m.shift^3*m.pressure/952
      +16101*o.z*o.a₂^2*m.shift*m.mix*m.pressure/476
      -1056789*o.z*o.a₂*m.shift*m.pressure^2/1497496
      -189*o.z*o.a₂*m.shift*m.pressure*m.g/17
      -97*o.f₃^2*o.a₂^2*m.pressure/5950
      +105*o.f₃*o.g₃*o.a₂*m.shift*m.pressure/34
      +97*o.g₃^2*o.a₂^2*m.pressure/2380-97*o.j₆*o.a₂^2*m.pressure/11900
      +16542537833*o.a₂^8/41604931368-30573401*o.a₂^5*m.pressure/47171124
      +2385*o.a₂^3*m.shift^2*m.pressure/12376
      +2385*o.a₂^3*m.mix*m.pressure/12376
      +2263627*o.a₂^2*m.pressure^2/7487480+873*o.a₂^2*m.pressure*m.g/11900
      -315*o.a₂*m.shift^4*m.pressure/136
      -945*o.a₂*m.shift^2*m.mix*m.pressure/136
      -315*o.a₂*m.mix^2*m.pressure/136-171*m.shift^2*m.pressure^2/104
      -405*m.mix*m.pressure^2/104 := by
  rw [l.h_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.coreF2,l.d14,l.coreF3,l.coreF4,l.d12,l.coreF5,
    l.coreF6,l.d10,l.coreF7,l.coreF8,l.d8,l.d7,l.coreF10,l.d6,l.d5,l.coreF12,l.d4,
    l.d3,l.coreF14,l.d2,l.d1,l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,l.tiltF5,l.tiltF6,
    l.e10,l.tiltF7,l.tiltF8,l.e8,l.tiltF9,l.e7,l.tiltF10,l.e6,l.tiltF11,l.e5,
    l.tiltF12,l.e4,l.e3,l.tiltF14,l.e2,l.e1]
  ring

set_option maxRecDepth 3600 in
set_option maxHeartbeats 2400000 in
lemma low16 : v₀.low m 16 =
    -31185*o.z^6*o.a₂*m.shift^4*m.pressure/544
      -93555*o.z^6*o.a₂*m.shift^2*m.mix*m.pressure/544
      -31185*o.z^6*o.a₂*m.mix^2*m.pressure/544
      -2504925*o.z^6*m.shift^2*m.pressure^2/50336
      -14175*o.z^6*m.mix*m.pressure^2/416
      -2187*o.z^5*o.a₂^2*m.shift^3*m.pressure/272
      -2187*o.z^5*o.a₂^2*m.shift*m.mix*m.pressure/136
      +223505325*o.z^5*o.a₂*m.shift*m.pressure^2/5989984
      -6237*o.z^5*m.shift^5*m.pressure/8
      -6237*o.z^5*m.shift^3*m.mix*m.pressure/2
      -18711*o.z^5*m.shift*m.mix^2*m.pressure/8
      -5325*o.z^4*o.a₂^3*m.shift^2*m.pressure/442
      -5325*o.z^4*o.a₂^3*m.mix*m.pressure/442
      -250258950*o.z^4*o.a₂^2*m.pressure^2/9172163
      -343035*o.z^4*o.a₂*m.shift^4*m.pressure/544
      -1029105*o.z^4*o.a₂*m.shift^2*m.mix*m.pressure/544
      -343035*o.z^4*o.a₂*m.mix^2*m.pressure/544
      +15019695*o.z^4*m.shift^2*m.pressure^2/352352
      +76005*o.z^4*m.mix*m.pressure^2/2912
      -4725*o.z^3*o.g₃^2*o.a₂*m.shift*m.pressure/272
      +525*o.z^3*o.j₆*o.a₂*m.shift*m.pressure/272
      +319649625*o.z^3*o.a₂^4*m.shift*m.pressure/20964944
      -7965*o.z^3*o.a₂^2*m.shift^3*m.pressure/136
      -7965*o.z^3*o.a₂^2*m.shift*m.mix*m.pressure/68
      -112016763*o.z^3*o.a₂*m.shift*m.pressure^2/2994992
      -675*o.z^3*o.a₂*m.shift*m.pressure*m.g/68
      +2835*o.z^3*m.shift^5*m.pressure/4
      +2835*o.z^3*m.shift^3*m.mix*m.pressure
      +8505*o.z^3*m.shift*m.mix^2*m.pressure/4
      +1575*o.z^2*o.f₃*o.g₃*o.a₂*m.shift*m.pressure/136
      +1251*o.z^2*o.g₃^2*o.a₂^2*m.pressure/272
      -945*o.z^2*o.g₃^2*m.shift^2*m.pressure/4
      -945*o.z^2*o.g₃^2*m.mix*m.pressure/4
      -1251*o.z^2*o.j₆*o.a₂^2*m.pressure/1904
      +105*o.z^2*o.j₆*m.shift^2*m.pressure/4
      +105*o.z^2*o.j₆*m.mix*m.pressure/4
      -61013257*o.z^2*o.a₂^5*m.pressure/2994992
      +35265*o.z^2*o.a₂^3*m.shift^2*m.pressure/3094
      +35265*o.z^2*o.a₂^3*m.mix*m.pressure/3094
      +1463274117*o.z^2*o.a₂^2*m.pressure^2/73377304
      +33777*o.z^2*o.a₂^2*m.pressure*m.g/9520
      +242865*o.z^2*o.a₂*m.shift^4*m.pressure/544
      +728595*o.z^2*o.a₂*m.shift^2*m.mix*m.pressure/544
      +242865*o.z^2*o.a₂*m.mix^2*m.pressure/544
      -1758969*o.z^2*m.shift^2*m.pressure^2/27104
      -675*o.z^2*m.shift^2*m.pressure*m.g/4
      -10179*o.z^2*m.mix*m.pressure^2/224
      -6453*o.z^2*m.mix*m.pressure*m.g/35
      -225*o.z*o.f₃^2*o.a₂*m.shift*m.pressure/136
      -1251*o.z*o.f₃*o.g₃*o.a₂^2*m.pressure/476
      +105*o.z*o.f₃*o.g₃*m.shift^2*m.pressure
      +105*o.z*o.f₃*o.g₃*m.mix*m.pressure
      -5565*o.z*o.g₃^2*o.a₂*m.shift*m.pressure/272
      +795*o.z*o.j₆*o.a₂*m.shift*m.pressure/272
      -177976833*o.z*o.a₂^4*m.shift*m.pressure/20964944
      +51435*o.z*o.a₂^2*m.shift^3*m.pressure/1904
      +51435*o.z*o.a₂^2*m.shift*m.mix*m.pressure/952
      +17396073*o.z*o.a₂*m.shift*m.pressure^2/5989984
      -1431*o.z*o.a₂*m.shift*m.pressure*m.g/68
      -945*o.z*m.shift^5*m.pressure/8-945*o.z*m.shift^3*m.mix*m.pressure/2
      -2835*o.z*m.shift*m.mix^2*m.pressure/8
      +1251*o.f₃^2*o.a₂^2*m.pressure/4760-15*o.f₃^2*m.shift^2*m.pressure/2
      -15*o.f₃^2*m.mix*m.pressure/2
      +795*o.f₃*o.g₃*o.a₂*m.shift*m.pressure/136
      -1251*o.g₃^2*o.a₂^2*m.pressure/1904
      +105*o.g₃^2*m.shift^2*m.pressure/4+105*o.g₃^2*m.mix*m.pressure/4
      +1251*o.j₆*o.a₂^2*m.pressure/9520-15*o.j₆*m.shift^2*m.pressure/4
      -15*o.j₆*m.mix*m.pressure/4-485759147351*o.a₂^8/110946483648
      +61013257*o.a₂^5*m.pressure/8984976
      -1929*o.a₂^3*m.shift^2*m.pressure/1547
      -1929*o.a₂^3*m.mix*m.pressure/1547
      -3665289*o.a₂^2*m.pressure^2/1497496
      -11259*o.a₂^2*m.pressure*m.g/9520
      -17685*o.a₂*m.shift^4*m.pressure/544
      -53055*o.a₂*m.shift^2*m.mix*m.pressure/544
      -17685*o.a₂*m.mix^2*m.pressure/544-297*m.shift^2*m.pressure^2/416
      +135*m.shift^2*m.pressure*m.g/4-2403*m.mix*m.pressure^2/416
      +2727*m.mix*m.pressure*m.g/70 := by
  rw [l.low_step]
  norm_num [offset,correction,Finset.sum_range_succ,l.mean10,l.drift10,l.a1,l.a₂,l.p14,l.a3,
    l.a4,l.p12,l.a5,l.a6,l.p10,l.a7,l.a8,l.p8,l.p7,l.a10,l.p6,l.p5,l.a12,l.p4,l.p3,
    l.a14,l.p2,l.p1]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
