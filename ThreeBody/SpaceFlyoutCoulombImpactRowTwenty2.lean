module

public import ThreeBody.SpaceFlyoutCoulombImpactRowTwenty1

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
set_option maxHeartbeats 1400000 in
lemma p14 : v₀.p 14 =
    -6237*o.z^6*m.shift^4*m.pressure/544
      -18711*o.z^6*m.shift^2*m.mix*m.pressure/544
      -6237*o.z^6*m.mix^2*m.pressure/544
      +10773*o.z^5*o.a₂*m.shift^3*m.pressure/2720
      +10773*o.z^5*o.a₂*m.shift*m.mix*m.pressure/1360
      +41715*o.z^5*m.shift*m.pressure^2/3808
      -74115*o.z^4*o.a₂^2*m.shift^2*m.pressure/14144
      -74115*o.z^4*o.a₂^2*m.mix*m.pressure/14144
      -226341*o.z^4*o.a₂*m.pressure^2/26656
      +8505*o.z^4*m.shift^4*m.pressure/544
      +25515*o.z^4*m.shift^2*m.mix*m.pressure/544
      +8505*o.z^4*m.mix^2*m.pressure/544
      -945*o.z^3*o.g₃^2*m.shift*m.pressure/272
      +105*o.z^3*o.j₆*m.shift*m.pressure/272
      +329955*o.z^3*o.a₂^3*m.shift*m.pressure/49504
      -1197*o.z^3*o.a₂*m.shift^3*m.pressure/272
      -1197*o.z^3*o.a₂*m.shift*m.mix*m.pressure/136
      -21249*o.z^3*m.shift*m.pressure^2/1904
      -135*o.z^3*m.shift*m.pressure*m.g/68
      +315*o.z^2*o.f₃*o.g₃*m.shift*m.pressure/136
      +2373*o.z^2*o.g₃^2*o.a₂*m.pressure/1360
      -339*o.z^2*o.j₆*o.a₂*m.pressure/1360
      -109985*o.z^2*o.a₂^4*m.pressure/12376
      +222345*o.z^2*o.a₂^2*m.shift^2*m.pressure/49504
      +222345*o.z^2*o.a₂^2*m.mix*m.pressure/49504
      +417897*o.z^2*o.a₂*m.pressure^2/66640
      +9153*o.z^2*o.a₂*m.pressure*m.g/6800
      -2835*o.z^2*m.shift^4*m.pressure/544
      -8505*o.z^2*m.shift^2*m.mix*m.pressure/544
      -2835*o.z^2*m.mix^2*m.pressure/544
      -45*o.z*o.f₃^2*m.shift*m.pressure/136
      -339*o.z*o.f₃*o.g₃*o.a₂*m.pressure/340
      +315*o.z*o.g₃^2*m.shift*m.pressure/272
      -45*o.z*o.j₆*m.shift*m.pressure/272
      -197973*o.z*o.a₂^3*m.shift*m.pressure/49504
      +513*o.z*o.a₂*m.shift^3*m.pressure/544
      +513*o.z*o.a₂*m.shift*m.mix*m.pressure/272
      +8343*o.z*m.shift*m.pressure^2/3808+81*o.z*m.shift*m.pressure*m.g/68
      +339*o.f₃^2*o.a₂*m.pressure/3400-45*o.f₃*o.g₃*m.shift*m.pressure/136
      -339*o.g₃^2*o.a₂*m.pressure/1360+339*o.j₆*o.a₂*m.pressure/6800
      -20852953*o.a₂^7/9356256+109985*o.a₂^4*m.pressure/37128
      -44469*o.a₂^2*m.shift^2*m.pressure/99008
      -44469*o.a₂^2*m.mix*m.pressure/99008-2013*o.a₂*m.pressure^2/2720
      -3051*o.a₂*m.pressure*m.g/6800+135*m.shift^4*m.pressure/544
      +405*m.shift^2*m.mix*m.pressure/544+135*m.mix^2*m.pressure/544 := by
  rw [l.first_cube (by decide)]
  norm_num [correction,Finset.sum_range_succ,l.a14,l.a1,l.a₂,l.p12,l.a3,l.a4,l.p10,l.a5,l.a6,
    l.p8,l.a7,l.a8,l.p6,l.p5,l.a10,l.p4,l.p3,l.a12,l.p2,l.p1]
  ring

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1400000 in
lemma coreF14 : v₀.coreF m 14 =
    6237*o.z^6*m.shift^4*m.pressure/272
      +18711*o.z^6*m.shift^2*m.mix*m.pressure/272
      +6237*o.z^6*m.mix^2*m.pressure/272
      -10773*o.z^5*o.a₂*m.shift^3*m.pressure/1360
      -10773*o.z^5*o.a₂*m.shift*m.mix*m.pressure/680
      -41715*o.z^5*m.shift*m.pressure^2/1904
      +74115*o.z^4*o.a₂^2*m.shift^2*m.pressure/7072
      +74115*o.z^4*o.a₂^2*m.mix*m.pressure/7072
      +226341*o.z^4*o.a₂*m.pressure^2/13328
      -104895*o.z^4*m.shift^4*m.pressure/272
      -314685*o.z^4*m.shift^2*m.mix*m.pressure/272
      -104895*o.z^4*m.mix^2*m.pressure/272
      +945*o.z^3*o.g₃^2*m.shift*m.pressure/136
      -105*o.z^3*o.j₆*m.shift*m.pressure/136
      -329955*o.z^3*o.a₂^3*m.shift*m.pressure/24752
      -30933*o.z^3*o.a₂*m.shift^3*m.pressure/136
      -30933*o.z^3*o.a₂*m.shift*m.mix*m.pressure/68
      +18495*o.z^3*m.shift*m.pressure^2/952
      +135*o.z^3*m.shift*m.pressure*m.g/34
      -315*o.z^2*o.f₃*o.g₃*m.shift*m.pressure/68
      -2373*o.z^2*o.g₃^2*o.a₂*m.pressure/680
      +339*o.z^2*o.j₆*o.a₂*m.pressure/680
      +109985*o.z^2*o.a₂^4*m.pressure/6188
      -282015*o.z^2*o.a₂^2*m.shift^2*m.pressure/24752
      -282015*o.z^2*o.a₂^2*m.mix*m.pressure/24752
      -417897*o.z^2*o.a₂*m.pressure^2/33320
      -9153*o.z^2*o.a₂*m.pressure*m.g/3400
      +67095*o.z^2*m.shift^4*m.pressure/272
      +201285*o.z^2*m.shift^2*m.mix*m.pressure/272
      +67095*o.z^2*m.mix^2*m.pressure/272
      +45*o.z*o.f₃^2*m.shift*m.pressure/68
      +339*o.z*o.f₃*o.g₃*o.a₂*m.pressure/170
      -7455*o.z*o.g₃^2*m.shift*m.pressure/136
      +1065*o.z*o.j₆*m.shift*m.pressure/136
      +23925*o.z*o.a₂^3*m.shift*m.pressure/3536
      +27027*o.z*o.a₂*m.shift^3*m.pressure/272
      +27027*o.z*o.a₂*m.shift*m.mix*m.pressure/136
      -4077*o.z*m.shift*m.pressure^2/272
      -1917*o.z*m.shift*m.pressure*m.g/34-339*o.f₃^2*o.a₂*m.pressure/1700
      +1065*o.f₃*o.g₃*m.shift*m.pressure/68+339*o.g₃^2*o.a₂*m.pressure/680
      -339*o.j₆*o.a₂*m.pressure/3400+20852953*o.a₂^7/4678128
      -109985*o.a₂^4*m.pressure/18564
      +68337*o.a₂^2*m.shift^2*m.pressure/49504
      +68337*o.a₂^2*m.mix*m.pressure/49504+2013*o.a₂*m.pressure^2/1360
      +3051*o.a₂*m.pressure*m.g/3400-4725*m.shift^4*m.pressure/272
      -14175*m.shift^2*m.mix*m.pressure/272-4725*m.mix^2*m.pressure/272 := by
  rw [l.diagonal (by decide)]
  norm_num [l.a14,l.low14]
  ring

set_option maxHeartbeats 1400000 in
lemma sqMean14 : v₀.sqMean m 14 =
    315*o.z^4*m.shift^2*m.mix*m.pressure/104-225*o.z^4*m.shift^2*m.mix*m.g/88
      +315*o.z^4*m.mix^2*m.pressure/104-225*o.z^4*m.mix^2*m.g/88
      +315*o.z^3*o.a₂*m.shift*m.mix*m.pressure/143
      -135*o.z^3*o.a₂*m.shift*m.mix*m.g/77
      +75*o.z^2*o.a₂^2*m.mix*m.pressure/8008
      -81*o.z^2*o.a₂^2*m.mix*m.g/4312
      -135*o.z^2*m.shift^2*m.mix*m.pressure/52
      +675*o.z^2*m.shift^2*m.mix*m.g/308-135*o.z^2*m.mix^2*m.pressure/52
      +675*o.z^2*m.mix^2*m.g/308-189*o.z*o.a₂*m.shift*m.mix*m.pressure/143
      +81*o.z*o.a₂*m.shift*m.mix*m.g/77-1213*o.a₂^5*m.mix/252252
      -25*o.a₂^2*m.mix*m.pressure/8008+27*o.a₂^2*m.mix*m.g/4312
      +27*m.shift^2*m.mix*m.pressure/104-135*m.shift^2*m.mix*m.g/616
      +27*m.mix^2*m.pressure/104-135*m.mix^2*m.g/616 := by
  rw [Rows.sqMean]
  norm_num [offset,l.c14,l.a10]
  ring

set_option maxRecDepth 3600 in
set_option maxHeartbeats 2400000 in
lemma mean14 : v₀.mean m 14 =
    6435*o.z^7*m.shift^5*m.mix/16+6435*o.z^7*m.shift^3*m.mix^2/4
      +19305*o.z^7*m.shift*m.mix^3/16+9009*o.z^6*o.a₂*m.shift^4*m.mix/16
      +27027*o.z^6*o.a₂*m.shift^2*m.mix^2/16+9009*o.z^6*o.a₂*m.mix^3/16
      +103365*o.z^6*m.shift^2*m.mix*m.pressure/4576
      +41445*o.z^6*m.mix^2*m.pressure/2288
      +5445*o.z^5*o.a₂^2*m.shift^3*m.mix/32
      +5445*o.z^5*o.a₂^2*m.shift*m.mix^2/16
      +3285*o.z^5*o.a₂*m.shift*m.mix*m.pressure/2288
      -9009*o.z^5*m.shift^5*m.mix/16-9009*o.z^5*m.shift^3*m.mix^2/4
      -27027*o.z^5*m.shift*m.mix^3/16+5005*o.z^4*o.g₃^2*m.shift^2*m.mix/16
      +5005*o.z^4*o.g₃^2*m.mix^2/16-385*o.z^4*o.j₆*m.shift^2*m.mix/16
      -385*o.z^4*o.j₆*m.mix^2/16+25*o.z^4*o.a₂^3*m.shift^2*m.mix/16
      +25*o.z^4*o.a₂^3*m.mix^2/16
      +13725*o.z^4*o.a₂^2*m.mix*m.pressure/112112
      -10395*o.z^4*o.a₂*m.shift^4*m.mix/16
      -31185*o.z^4*o.a₂*m.shift^2*m.mix^2/16-10395*o.z^4*o.a₂*m.mix^3/16
      +157455*o.z^4*m.shift^2*m.mix*m.pressure/4576
      +12465*o.z^4*m.shift^2*m.mix*m.g/88
      +53865*o.z^4*m.mix^2*m.pressure/2288+12132*o.z^4*m.mix^2*m.g/77
      -385*o.z^3*o.f₃*o.g₃*m.shift^2*m.mix/2-385*o.z^3*o.f₃*o.g₃*m.mix^2/2
      +1155*o.z^3*o.g₃^2*o.a₂*m.shift*m.mix/8
      -105*o.z^3*o.j₆*o.a₂*m.shift*m.mix/8
      +575*o.z^3*o.a₂^4*m.shift*m.mix/1848
      -2475*o.z^3*o.a₂^2*m.shift^3*m.mix/16
      -2475*o.z^3*o.a₂^2*m.shift*m.mix^2/8
      +181785*o.z^3*o.a₂*m.shift*m.mix*m.pressure/8008
      +25065*o.z^3*o.a₂*m.shift*m.mix*m.g/308
      +3465*o.z^3*m.shift^5*m.mix/16+3465*o.z^3*m.shift^3*m.mix^2/4
      +10395*o.z^3*m.shift*m.mix^3/16+105*o.z^2*o.f₃^2*m.shift^2*m.mix/4
      +105*o.z^2*o.f₃^2*m.mix^2/4-315*o.z^2*o.f₃*o.g₃*o.a₂*m.shift*m.mix/4
      +15*o.z^2*o.g₃^2*o.a₂^2*m.mix/16-1155*o.z^2*o.g₃^2*m.shift^2*m.mix/8
      -1155*o.z^2*o.g₃^2*m.mix^2/8-5*o.z^2*o.j₆*o.a₂^2*m.mix/48
      +105*o.z^2*o.j₆*m.shift^2*m.mix/8+105*o.z^2*o.j₆*m.mix^2/8
      -6065*o.z^2*o.a₂^5*m.mix/168168-25*o.z^2*o.a₂^3*m.shift^2*m.mix/24
      -25*o.z^2*o.a₂^3*m.mix^2/24-5025*o.z^2*o.a₂^2*m.mix*m.pressure/56056
      +3009*o.z^2*o.a₂^2*m.mix*m.g/4312+2835*o.z^2*o.a₂*m.shift^4*m.mix/16
      +8505*o.z^2*o.a₂*m.shift^2*m.mix^2/16+2835*o.z^2*o.a₂*m.mix^3/16
      -44445*o.z^2*m.shift^2*m.mix*m.pressure/4576
      -14655*o.z^2*m.shift^2*m.mix*m.g/154
      -11985*o.z^2*m.mix^2*m.pressure/2288-7773*o.z^2*m.mix^2*m.g/77
      +35*o.z*o.f₃^2*o.a₂*m.shift*m.mix/4-5*o.z*o.f₃*o.g₃*o.a₂^2*m.mix/12
      +105*o.z*o.f₃*o.g₃*m.shift^2*m.mix/2+105*o.z*o.f₃*o.g₃*m.mix^2/2
      -315*o.z*o.g₃^2*o.a₂*m.shift*m.mix/8
      +35*o.z*o.j₆*o.a₂*m.shift*m.mix/8-575*o.z*o.a₂^4*m.shift*m.mix/4312
      +825*o.z*o.a₂^2*m.shift^3*m.mix/32+825*o.z*o.a₂^2*m.shift*m.mix^2/16
      -17973*o.z*o.a₂*m.shift*m.mix*m.pressure/16016
      -10881*o.z*o.a₂*m.shift*m.mix*m.g/308-315*o.z*m.shift^5*m.mix/16
      -315*o.z*m.shift^3*m.mix^2/4-945*o.z*m.shift*m.mix^3/16
      +5*o.f₃^2*o.a₂^2*m.mix/168-35*o.f₃^2*m.shift^2*m.mix/12
      -35*o.f₃^2*m.mix^2/12+35*o.f₃*o.g₃*o.a₂*m.shift*m.mix/4
      -5*o.g₃^2*o.a₂^2*m.mix/48+105*o.g₃^2*m.shift^2*m.mix/16
      +105*o.g₃^2*m.mix^2/16+5*o.j₆*o.a₂^2*m.mix/336
      -35*o.j₆*m.shift^2*m.mix/48-35*o.j₆*m.mix^2/48
      +1213*o.a₂^5*m.mix/168168+25*o.a₂^3*m.shift^2*m.mix/336
      +25*o.a₂^3*m.mix^2/336+75*o.a₂^2*m.mix*m.pressure/16016
      -309*o.a₂^2*m.mix*m.g/2156-105*o.a₂*m.shift^4*m.mix/16
      -315*o.a₂*m.shift^2*m.mix^2/16-105*o.a₂*m.mix^3/16
      -357*m.shift^2*m.mix*m.pressure/416+4245*m.shift^2*m.mix*m.g/616
      -471*m.mix^2*m.pressure/208+642*m.mix^2*m.g/77 := by
  rw [l.mean_step (by decide)]
  norm_num [Rows.adjustMean,correction,Finset.sum_range_succ,l.sqMean14,l.sqMean1,l.sqMean2,
    l.sqMean3,l.mean11,l.sqMean4,l.mean10,l.sqMean5,l.sqMean6,l.mean8,l.sqMean7,
    l.sqMean8,l.mean6,l.mean5,l.sqMean10,l.mean4,l.sqMean11,l.mean2,l.mean1,sqDiff1,
    l.sqDiff2,l.drift12,l.sqDiff3,l.sqDiff4,l.drift10,l.sqDiff5,l.drift9,l.sqDiff6,
    l.drift8,l.sqDiff7,l.drift7,l.sqDiff8,l.drift6,l.sqDiff9,l.drift5,l.sqDiff10,
    l.drift4,l.drift3,l.sqDiff12,l.drift2,l.drift1]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
