module

public import ThreeBody.SpaceFlyoutCoulombImpactRowEighteen1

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
lemma mean12 : v₀.mean m 12 =
    3003*o.z^6*m.shift^4*m.mix/16+9009*o.z^6*m.shift^2*m.mix^2/16
      +3003*o.z^6*m.mix^3/16+3465*o.z^5*o.a₂*m.shift^3*m.mix/16
      +3465*o.z^5*o.a₂*m.shift*m.mix^2/8
      +1215*o.z^5*m.shift*m.mix*m.pressure/176
      +675*o.z^4*o.a₂^2*m.shift^2*m.mix/16+675*o.z^4*o.a₂^2*m.mix^2/16
      -225*o.z^4*o.a₂*m.mix*m.pressure/616-3465*o.z^4*m.shift^4*m.mix/16
      -10395*o.z^4*m.shift^2*m.mix^2/16-3465*o.z^4*m.mix^3/16
      +385*o.z^3*o.g₃^2*m.shift*m.mix/4-35*o.z^3*o.j₆*m.shift*m.mix/4
      -25*o.z^3*o.a₂^3*m.shift*m.mix/24-1575*o.z^3*o.a₂*m.shift^3*m.mix/8
      -1575*o.z^3*o.a₂*m.shift*m.mix^2/4
      +8115*o.z^3*m.shift*m.mix*m.pressure/616+55*o.z^3*m.shift*m.mix*m.g
      -105*o.z^2*o.f₃*o.g₃*m.shift*m.mix/2+105*o.z^2*o.g₃^2*o.a₂*m.mix/4
      -35*o.z^2*o.j₆*o.a₂*m.mix/12+1075*o.z^2*o.a₂^4*m.mix/17248
      -225*o.z^2*o.a₂^2*m.shift^2*m.mix/8-225*o.z^2*o.a₂^2*m.mix^2/8
      +1215*o.z^2*o.a₂*m.mix*m.pressure/308+159*o.z^2*o.a₂*m.mix*m.g/8
      +945*o.z^2*m.shift^4*m.mix/16+2835*o.z^2*m.shift^2*m.mix^2/16
      +945*o.z^2*m.mix^3/16+35*o.z*o.f₃^2*m.shift*m.mix/6
      -35*o.z*o.f₃*o.g₃*o.a₂*m.mix/3-105*o.z*o.g₃^2*m.shift*m.mix/4
      +35*o.z*o.j₆*m.shift*m.mix/12+25*o.z*o.a₂^3*m.shift*m.mix/56
      +525*o.z*o.a₂*m.shift^3*m.mix/16+525*o.z*o.a₂*m.shift*m.mix^2/8
      -207*o.z*m.shift*m.mix*m.pressure/1232-24*o.z*m.shift*m.mix*m.g
      +5*o.f₃^2*o.a₂*m.mix/6+35*o.f₃*o.g₃*m.shift*m.mix/6+35*o.g₃^4/72
      -35*o.g₃^2*o.j₆/108-35*o.g₃^2*o.a₂*m.mix/12+187*o.g₃^2*m.g/72
      +5*o.j₆^2/216+5*o.j₆*o.a₂*m.mix/12-29*o.j₆*m.g/72
      -215*o.a₂^4*m.mix/17248+225*o.a₂^2*m.shift^2*m.mix/112
      +225*o.a₂^2*m.mix^2/112+45*o.a₂*m.mix*m.pressure/88
      -33*o.a₂*m.mix*m.g/8-35*m.shift^4*m.mix/16-105*m.shift^2*m.mix^2/16
      -35*m.mix^3/16+7*m.g^2/4 := by
  rw [l.mean_step (by decide)]
  norm_num [Rows.adjustMean,correction,Finset.sum_range_succ,l.sqMean12,l.sqMean1,l.sqMean2,
    l.sqMean3,l.mean9,l.sqMean4,l.mean8,l.sqMean5,l.sqMean6,l.mean6,l.mean5,
    l.sqMean8,l.mean4,l.sqMean9,l.mean3,l.mean2,l.mean1,sqDiff1,l.sqDiff2,l.drift10,
    l.sqDiff3,l.sqDiff4,l.drift8,l.sqDiff5,l.drift7,l.sqDiff6,l.drift6,l.sqDiff7,
    l.drift5,l.sqDiff8,l.drift4,l.drift3,l.sqDiff10,l.drift2,l.drift1]
  ring

set_option maxHeartbeats 1400000 in
lemma tiltF14 : v₀.tiltF m 14 =
    6237*o.z^5*m.shift^4*m.pressure/8+18711*o.z^5*m.shift^2*m.mix*m.pressure/8
      +6237*o.z^5*m.mix^2*m.pressure/8
      +2835*o.z^4*o.a₂*m.shift^3*m.pressure/4
      +2835*o.z^4*o.a₂*m.shift*m.mix*m.pressure/2
      +20655*o.z^4*m.shift*m.pressure^2/1232
      +135*o.z^3*o.a₂^2*m.shift^2*m.pressure/2
      +135*o.z^3*o.a₂^2*m.mix*m.pressure/2-162*o.z^3*o.a₂*m.pressure^2/77
      -2835*o.z^3*m.shift^4*m.pressure/4
      -8505*o.z^3*m.shift^2*m.mix*m.pressure/4
      -2835*o.z^3*m.mix^2*m.pressure/4
      +945*o.z^2*o.g₃^2*m.shift*m.pressure/4
      -105*o.z^2*o.j₆*m.shift*m.pressure/4
      -15*o.z^2*o.a₂^3*m.shift*m.pressure/14
      -945*o.z^2*o.a₂*m.shift^3*m.pressure/2
      -945*o.z^2*o.a₂*m.shift*m.mix*m.pressure
      +28701*o.z^2*m.shift*m.pressure^2/616
      +675*o.z^2*m.shift*m.pressure*m.g/4
      -105*o.z*o.f₃*o.g₃*m.shift*m.pressure
      +105*o.z*o.g₃^2*o.a₂*m.pressure/4-15*o.z*o.j₆*o.a₂*m.pressure/4
      -2841*o.z*o.a₂^4*m.pressure/4312
      -405*o.z*o.a₂^2*m.shift^2*m.pressure/14
      -405*o.z*o.a₂^2*m.mix*m.pressure/14+351*o.z*o.a₂*m.pressure^2/77
      +27*o.z*o.a₂*m.pressure*m.g+945*o.z*m.shift^4*m.pressure/8
      +2835*o.z*m.shift^2*m.mix*m.pressure/8+945*o.z*m.mix^2*m.pressure/8
      +15*o.f₃^2*m.shift*m.pressure/2-15*o.f₃*o.g₃*o.a₂*m.pressure/2
      -105*o.g₃^2*m.shift*m.pressure/4+15*o.j₆*m.shift*m.pressure/4
      +3*o.a₂^3*m.shift*m.pressure/14+135*o.a₂*m.shift^3*m.pressure/4
      +135*o.a₂*m.shift*m.mix*m.pressure/2+27*m.shift*m.pressure^2/16
      -135*m.shift*m.pressure*m.g/4 := by
  rw [l.tilt_step]
  norm_num [offset,l.drift10]
  ring

set_option maxHeartbeats 1400000 in
lemma h14 : v₀.h 14 =
    567*o.z^5*o.a₂*m.shift^3*m.pressure/10
      +567*o.z^5*o.a₂*m.shift*m.mix*m.pressure/5
      +1215*o.z^5*m.shift*m.pressure^2/77
      +1215*o.z^4*o.a₂^2*m.shift^2*m.pressure/52
      +1215*o.z^4*o.a₂^2*m.mix*m.pressure/52-81*o.z^4*o.a₂*m.pressure^2/22
      +435*o.z^3*o.a₂^3*m.shift*m.pressure/1001
      -63*o.z^3*o.a₂*m.shift^3*m.pressure
      -126*o.z^3*o.a₂*m.shift*m.mix*m.pressure
      +54*o.z^3*m.shift*m.pressure^2/77+42*o.z^2*o.g₃^2*o.a₂*m.pressure/5
      -6*o.z^2*o.j₆*o.a₂*m.pressure/5-27165*o.z^2*o.a₂^4*m.pressure/14014
      -3645*o.z^2*o.a₂^2*m.shift^2*m.pressure/182
      -3645*o.z^2*o.a₂^2*m.mix*m.pressure/182
      +432*o.z^2*o.a₂*m.pressure^2/55+162*o.z^2*o.a₂*m.pressure*m.g/25
      -24*o.z*o.f₃*o.g₃*o.a₂*m.pressure/5
      -261*o.z*o.a₂^3*m.shift*m.pressure/1001
      +27*o.z*o.a₂*m.shift^3*m.pressure/2
      +27*o.z*o.a₂*m.shift*m.mix*m.pressure
      +243*o.z*m.shift*m.pressure^2/77+12*o.f₃^2*o.a₂*m.pressure/25
      -6*o.g₃^2*o.a₂*m.pressure/5+6*o.j₆*o.a₂*m.pressure/25
      -33227*o.a₂^7/72072+9055*o.a₂^4*m.pressure/14014
      +729*o.a₂^2*m.shift^2*m.pressure/364+729*o.a₂^2*m.mix*m.pressure/364
      +153*o.a₂*m.pressure^2/110-54*o.a₂*m.pressure*m.g/25 := by
  rw [l.h_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.coreF2,l.d12,l.coreF3,l.coreF4,l.d10,l.coreF5,
    l.coreF6,l.d8,l.coreF7,l.coreF8,l.d6,l.d5,l.coreF10,l.d4,l.d3,l.coreF12,l.d2,
    l.d1,l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,l.tiltF5,l.tiltF6,l.e8,l.tiltF7,
    l.tiltF8,l.e6,l.tiltF9,l.e5,l.tiltF10,l.e4,l.e3,l.tiltF12,l.e2,l.e1]
  ring

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1400000 in
lemma low14 : v₀.low m 14 =
    -567*o.z^5*o.a₂*m.shift^3*m.pressure/16
      -567*o.z^5*o.a₂*m.shift*m.mix*m.pressure/8
      -2025*o.z^5*m.shift*m.pressure^2/88
      +2025*o.z^4*o.a₂^2*m.shift^2*m.pressure/416
      +2025*o.z^4*o.a₂^2*m.mix*m.pressure/416
      +147285*o.z^4*o.a₂*m.pressure^2/8624
      -2835*o.z^4*m.shift^4*m.pressure/8
      -8505*o.z^4*m.shift^2*m.mix*m.pressure/8
      -2835*o.z^4*m.mix^2*m.pressure/8
      -211425*o.z^3*o.a₂^3*m.shift*m.pressure/16016
      -1575*o.z^3*o.a₂*m.shift^3*m.pressure/8
      -1575*o.z^3*o.a₂*m.shift*m.mix*m.pressure/4
      +1431*o.z^3*m.shift*m.pressure^2/77
      -21*o.z^2*o.g₃^2*o.a₂*m.pressure/4+3*o.z^2*o.j₆*o.a₂*m.pressure/4
      +569845*o.z^2*o.a₂^4*m.pressure/32032
      -9585*o.z^2*o.a₂^2*m.shift^2*m.pressure/1456
      -9585*o.z^2*o.a₂^2*m.mix*m.pressure/1456
      -56223*o.z^2*o.a₂*m.pressure^2/4312-81*o.z^2*o.a₂*m.pressure*m.g/20
      +945*o.z^2*m.shift^4*m.pressure/4
      +2835*o.z^2*m.shift^2*m.mix*m.pressure/4
      +945*o.z^2*m.mix^2*m.pressure/4+3*o.z*o.f₃*o.g₃*o.a₂*m.pressure
      -105*o.z*o.g₃^2*m.shift*m.pressure/2
      +15*o.z*o.j₆*m.shift*m.pressure/2
      +15303*o.z*o.a₂^3*m.shift*m.pressure/2288
      +1485*o.z*o.a₂*m.shift^3*m.pressure/16
      +1485*o.z*o.a₂*m.shift*m.mix*m.pressure/8
      -9369*o.z*m.shift*m.pressure^2/616-54*o.z*m.shift*m.pressure*m.g
      -3*o.f₃^2*o.a₂*m.pressure/10+15*o.f₃*o.g₃*m.shift*m.pressure
      +3*o.g₃^2*o.a₂*m.pressure/4-3*o.j₆*o.a₂*m.pressure/20
      +6755339*o.a₂^7/1513512-569845*o.a₂^4*m.pressure/96096
      +2619*o.a₂^2*m.shift^2*m.pressure/2912
      +2619*o.a₂^2*m.mix*m.pressure/2912+237*o.a₂*m.pressure^2/176
      +27*o.a₂*m.pressure*m.g/20-135*m.shift^4*m.pressure/8
      -405*m.shift^2*m.mix*m.pressure/8-135*m.mix^2*m.pressure/8 := by
  rw [l.low_step]
  norm_num [offset,correction,Finset.sum_range_succ,l.mean8,l.drift8,l.a1,l.a₂,l.p12,l.a3,l.a4,
    l.p10,l.a5,l.a6,l.p8,l.a7,l.a8,l.p6,l.p5,l.a10,l.p4,l.p3,l.a12,l.p2,l.p1]
  ring

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1400000 in
lemma a14 : v₀.a 14 =
    2079*o.z^6*m.shift^4*m.pressure/272
      +6237*o.z^6*m.shift^2*m.mix*m.pressure/272
      +2079*o.z^6*m.mix^2*m.pressure/272
      +6237*o.z^5*o.a₂*m.shift^3*m.pressure/680
      +6237*o.z^5*o.a₂*m.shift*m.mix*m.pressure/340
      +7695*o.z^5*m.shift*m.pressure^2/20944
      +6615*o.z^4*o.a₂^2*m.shift^2*m.pressure/3536
      +6615*o.z^4*o.a₂^2*m.mix*m.pressure/3536
      -2349*o.z^4*o.a₂*m.pressure^2/73304
      -2835*o.z^4*m.shift^4*m.pressure/272
      -8505*o.z^4*m.shift^2*m.mix*m.pressure/272
      -2835*o.z^4*m.mix^2*m.pressure/272
      +315*o.z^3*o.g₃^2*m.shift*m.pressure/136
      -35*o.z^3*o.j₆*m.shift*m.pressure/136
      -105*o.z^3*o.a₂^3*m.shift*m.pressure/2431
      -693*o.z^3*o.a₂*m.shift^3*m.pressure/68
      -693*o.z^3*o.a₂*m.shift*m.mix*m.pressure/34
      +2943*o.z^3*m.shift*m.pressure^2/10472
      +45*o.z^3*m.shift*m.pressure*m.g/34
      -105*o.z^2*o.f₃*o.g₃*m.shift*m.pressure/68
      +399*o.z^2*o.g₃^2*o.a₂*m.pressure/680
      -57*o.z^2*o.j₆*o.a₂*m.pressure/680
      -2895*o.z^2*o.a₂^4*m.pressure/544544
      -2835*o.z^2*o.a₂^2*m.shift^2*m.pressure/1768
      -2835*o.z^2*o.a₂^2*m.mix*m.pressure/1768
      +7587*o.z^2*o.a₂*m.pressure^2/45815
      +1539*o.z^2*o.a₂*m.pressure*m.g/3400
      +945*o.z^2*m.shift^4*m.pressure/272
      +2835*o.z^2*m.shift^2*m.mix*m.pressure/272
      +945*o.z^2*m.mix^2*m.pressure/272
      +15*o.z*o.f₃^2*m.shift*m.pressure/68
      -57*o.z*o.f₃*o.g₃*o.a₂*m.pressure/170
      -105*o.z*o.g₃^2*m.shift*m.pressure/136
      +15*o.z*o.j₆*m.shift*m.pressure/136
      +63*o.z*o.a₂^3*m.shift*m.pressure/2431
      +297*o.z*o.a₂*m.shift^3*m.pressure/136
      +297*o.z*o.a₂*m.shift*m.mix*m.pressure/68
      +1539*o.z*m.shift*m.pressure^2/20944
      -27*o.z*m.shift*m.pressure*m.g/34+57*o.f₃^2*o.a₂*m.pressure/1700
      +15*o.f₃*o.g₃*m.shift*m.pressure/68-57*o.g₃^2*o.a₂*m.pressure/680
      +57*o.j₆*o.a₂*m.pressure/3400-33227*o.a₂^7/17153136
      +965*o.a₂^4*m.pressure/544544+567*o.a₂^2*m.shift^2*m.pressure/3536
      +567*o.a₂^2*m.mix*m.pressure/3536+333*o.a₂*m.pressure^2/7480
      -513*o.a₂*m.pressure*m.g/3400-45*m.shift^4*m.pressure/272
      -135*m.shift^2*m.mix*m.pressure/272-45*m.mix^2*m.pressure/272 := by
  rw [l.a_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.h14,l.low14,l.tiltF14,l.coreF1,l.coreF2,l.a12,l.coreF3,
    l.coreF4,l.a10,l.coreF5,l.coreF6,l.a8,l.coreF7,l.coreF8,l.a6,l.a5,l.coreF10,
    l.a4,l.a3,l.coreF12,l.a₂,l.a1,l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,l.tiltF5,
    l.tiltF6,l.b8,l.tiltF7,l.tiltF8,l.b6,l.tiltF9,l.b5,l.tiltF10,l.b4,l.tiltF11,
    l.b3,l.tiltF12,l.b2,l.b1]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
