module

public import ThreeBody.SpaceFlyoutCoulombImpactRowNineteen3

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
lemma i10 : v₀.i 10 = 9*o.z*o.a₂^2*m.g/7 := by
  rw [l.i_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.coreF2,l.f8,l.coreF3,l.coreF4,l.f6,l.coreF5,
    l.f4,l.coreF7,l.f2,l.f1,l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,l.tiltF5,l.g4,
    l.tiltF7,l.g2,l.g1,l.recoilF1,l.recoilF2,l.recoilF3,l.recoilF4,l.recoilF5,
    l.recoilF6,l.d3,l.recoilF8,l.d1,outerF1,outerF2,outerF3,outerF4,outerF5,
    l.outerF6,l.e4,l.e3,l.outerF8,l.e1]
  ring

lemma e10 : v₀.e 10 =
    945*o.z^5*m.shift^2*m.pressure/1144+945*o.z^5*m.mix*m.pressure/1144
      -1125*o.z^4*o.a₂*m.shift*m.pressure/2288
      +16425*o.z^3*o.a₂^2*m.pressure/28028
      +4275*o.z^3*m.shift^2*m.pressure/572+4275*o.z^3*m.mix*m.pressure/572
      +4725*o.z^2*o.a₂*m.shift*m.pressure/1144+16465*o.z*o.a₂^5/112112
      -13275*o.z*o.a₂^2*m.pressure/28028+3*o.z*o.a₂^2*m.g/14
      -5535*o.z*m.shift^2*m.pressure/1144-5535*o.z*m.mix*m.pressure/1144
      -225*o.a₂*m.shift*m.pressure/176 := by
  rw [l.e_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.i10,l.coreF10,l.tiltF10,l.coreF1,l.coreF2,l.b8,l.coreF3,
    l.coreF4,l.b6,l.coreF5,l.coreF6,l.b4,l.coreF7,l.coreF8,l.b2,l.b1,l.tiltF1,
    l.tiltF2,l.tiltF3,l.tiltF4,l.tiltF5,l.c4,l.tiltF7,l.c2,l.c1]
  ring

lemma f10 : v₀.f 10 =
    -135*o.z^3*m.mix*m.g/14+9*o.z*o.a₂^2*m.g/28+81*o.z*m.mix*m.g/14 := by
  rw [l.f_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.i10,l.recoilF10,l.outerF10,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.recoilF5,l.recoilF6,l.a3,l.recoilF8,l.a1,outerF1,
    outerF2,outerF3,outerF4,outerF5,l.outerF6,l.b4,l.outerF7,l.outerF8,l.b1]
  ring

set_option maxHeartbeats 1400000 in
lemma b10 : v₀.b 10 =
    189*o.z^5*m.shift^2*m.pressure/2288+189*o.z^5*m.mix*m.pressure/2288
      -225*o.z^4*o.a₂*m.shift*m.pressure/4576
      +3285*o.z^3*o.a₂^2*m.pressure/56056
      +855*o.z^3*m.shift^2*m.pressure/1144+855*o.z^3*m.mix*m.pressure/1144
      -27*o.z^3*m.mix*m.g/28+945*o.z^2*o.a₂*m.shift*m.pressure/2288
      +3293*o.z*o.a₂^5/224224-2655*o.z*o.a₂^2*m.pressure/56056
      +3*o.z*o.a₂^2*m.g/56-1107*o.z*m.shift^2*m.pressure/2288
      -1107*o.z*m.mix*m.pressure/2288+81*o.z*m.mix*m.g/140
      -45*o.a₂*m.shift*m.pressure/352 := by
  rw [l.b_step (by decide)]
  norm_num [l.e10,l.f10]
  ring

set_option maxHeartbeats 1400000 in
lemma sqDiff12 : v₀.sqDiff m 12 =
    189*o.z^5*m.shift^2*m.pressure/1144+189*o.z^5*m.mix*m.pressure/1144
      -225*o.z^4*o.a₂*m.shift*m.pressure/2288
      +3285*o.z^3*o.a₂^2*m.pressure/28028
      -315*o.z^3*m.shift^2*m.pressure/572+855*o.z^3*m.mix*m.pressure/572
      -27*o.z^3*m.mix*m.g/14-225*o.z^2*o.a₂*m.shift*m.pressure/1144
      +3293*o.z*o.a₂^5/112112-2655*o.z*o.a₂^2*m.pressure/28028
      +3*o.z*o.a₂^2*m.g/28+27*o.z*m.shift^2*m.pressure/104
      -1107*o.z*m.mix*m.pressure/1144+81*o.z*m.mix*m.g/70
      -215*o.a₂^4*m.shift/25872+15*o.a₂*m.shift*m.pressure/176 := by
  rw [Rows.sqDiff]
  norm_num [offset,l.a8,l.b10]
  ring

set_option maxRecDepth 3600 in
set_option maxHeartbeats 2400000 in
lemma drift12 : v₀.drift m 12 =
    -3003*o.z^6*m.shift^5/16-3003*o.z^6*m.shift^3*m.mix/4
      -9009*o.z^6*m.shift*m.mix^2/16-3465*o.z^5*o.a₂*m.shift^4/16
      -10395*o.z^5*o.a₂*m.shift^2*m.mix/16-3465*o.z^5*o.a₂*m.mix^2/16
      -8181*o.z^5*m.shift^2*m.pressure/1144
      -13437*o.z^5*m.mix*m.pressure/2288-675*o.z^4*o.a₂^2*m.shift^3/16
      -675*o.z^4*o.a₂^2*m.shift*m.mix/8
      +16425*o.z^4*o.a₂*m.shift*m.pressure/32032+3465*o.z^4*m.shift^5/16
      +3465*o.z^4*m.shift^3*m.mix/4+10395*o.z^4*m.shift*m.mix^2/16
      -385*o.z^3*o.g₃^2*m.shift^2/4-385*o.z^3*o.g₃^2*m.mix/4
      +35*o.z^3*o.j₆*m.shift^2/4+35*o.z^3*o.j₆*m.mix/4
      +25*o.z^3*o.a₂^3*m.shift^2/24+25*o.z^3*o.a₂^3*m.mix/24
      -9855*o.z^3*o.a₂^2*m.pressure/56056+1575*o.z^3*o.a₂*m.shift^4/8
      +4725*o.z^3*o.a₂*m.shift^2*m.mix/8+1575*o.z^3*o.a₂*m.mix^2/8
      -61725*o.z^3*m.shift^2*m.pressure/4004-105*o.z^3*m.shift^2*m.g/2
      -86595*o.z^3*m.mix*m.pressure/8008-408*o.z^3*m.mix*m.g/7
      +105*o.z^2*o.f₃*o.g₃*m.shift^2/2+105*o.z^2*o.f₃*o.g₃*m.mix/2
      -105*o.z^2*o.g₃^2*o.a₂*m.shift/4+35*o.z^2*o.j₆*o.a₂*m.shift/12
      -1075*o.z^2*o.a₂^4*m.shift/17248+225*o.z^2*o.a₂^2*m.shift^3/8
      +225*o.z^2*o.a₂^2*m.shift*m.mix/4
      -83025*o.z^2*o.a₂*m.shift*m.pressure/16016
      -75*o.z^2*o.a₂*m.shift*m.g/4-945*o.z^2*m.shift^5/16
      -945*o.z^2*m.shift^3*m.mix/4-2835*o.z^2*m.shift*m.mix^2/16
      -35*o.z*o.f₃^2*m.shift^2/6-35*o.z*o.f₃^2*m.mix/6
      +35*o.z*o.f₃*o.g₃*o.a₂*m.shift/3+5*o.z*o.g₃^2*o.a₂^2/8
      +105*o.z*o.g₃^2*m.shift^2/4+105*o.z*o.g₃^2*m.mix/4
      -5*o.z*o.j₆*o.a₂^2/56-35*o.z*o.j₆*m.shift^2/12-35*o.z*o.j₆*m.mix/12
      -9879*o.z*o.a₂^5/224224-25*o.z*o.a₂^3*m.shift^2/56
      -25*o.z*o.a₂^3*m.mix/56+7965*o.z*o.a₂^2*m.pressure/56056
      +9*o.z*o.a₂^2*m.g/14-525*o.z*o.a₂*m.shift^4/16
      -1575*o.z*o.a₂*m.shift^2*m.mix/16-525*o.z*o.a₂*m.mix^2/16
      +1179*o.z*m.shift^2*m.pressure/728+45*o.z*m.shift^2*m.g/2
      +10377*o.z*m.mix*m.pressure/16016+828*o.z*m.mix*m.g/35
      -5*o.f₃^2*o.a₂*m.shift/6-5*o.f₃*o.g₃*o.a₂^2/28
      -35*o.f₃*o.g₃*m.shift^2/6-35*o.f₃*o.g₃*m.mix/6
      +35*o.g₃^2*o.a₂*m.shift/12-5*o.j₆*o.a₂*m.shift/12
      +215*o.a₂^4*m.shift/17248-225*o.a₂^2*m.shift^3/112
      -225*o.a₂^2*m.shift*m.mix/56-45*o.a₂*m.shift*m.pressure/352
      +15*o.a₂*m.shift*m.g/4+35*m.shift^5/16+35*m.shift^3*m.mix/4
      +105*m.shift*m.mix^2/16 := by
  rw [l.drift_step (by decide)]
  norm_num [Rows.adjustDiff,correction,Finset.sum_range_succ,l.sqDiff12,l.sqMean1,l.sqMean2,
    l.sqMean3,l.drift9,l.sqMean4,l.drift8,l.sqMean5,l.sqMean6,l.drift6,l.sqMean7,
    l.sqMean8,l.drift4,l.drift3,l.sqMean10,l.drift2,l.drift1,sqDiff1,l.sqDiff2,
    l.mean10,l.sqDiff3,l.sqDiff4,l.mean8,l.sqDiff5,l.mean7,l.sqDiff6,l.mean6,
    l.mean5,l.sqDiff8,l.mean4,l.sqDiff9,l.mean3,l.mean2,l.mean1,l.drift10,l.drift7,
    l.sqDiff7,l.drift5,l.sqDiff10]
  ring

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1400000 in
lemma d14 : v₀.d 14 =
    14553*o.z^6*m.shift^4*m.pressure/272
      +43659*o.z^6*m.shift^2*m.mix*m.pressure/272
      +14553*o.z^6*m.mix^2*m.pressure/272
      +43659*o.z^5*o.a₂*m.shift^3*m.pressure/680
      +43659*o.z^5*o.a₂*m.shift*m.mix*m.pressure/340
      +7695*o.z^5*m.shift*m.pressure^2/2992
      +46305*o.z^4*o.a₂^2*m.shift^2*m.pressure/3536
      +46305*o.z^4*o.a₂^2*m.mix*m.pressure/3536
      -2349*o.z^4*o.a₂*m.pressure^2/10472
      -19845*o.z^4*m.shift^4*m.pressure/272
      -59535*o.z^4*m.shift^2*m.mix*m.pressure/272
      -19845*o.z^4*m.mix^2*m.pressure/272
      +2205*o.z^3*o.g₃^2*m.shift*m.pressure/136
      -245*o.z^3*o.j₆*m.shift*m.pressure/136
      -735*o.z^3*o.a₂^3*m.shift*m.pressure/2431
      -4851*o.z^3*o.a₂*m.shift^3*m.pressure/68
      -4851*o.z^3*o.a₂*m.shift*m.mix*m.pressure/34
      +2943*o.z^3*m.shift*m.pressure^2/1496
      +315*o.z^3*m.shift*m.pressure*m.g/34
      -735*o.z^2*o.f₃*o.g₃*m.shift*m.pressure/68
      +2793*o.z^2*o.g₃^2*o.a₂*m.pressure/680
      -399*o.z^2*o.j₆*o.a₂*m.pressure/680
      -2895*o.z^2*o.a₂^4*m.pressure/77792
      -19845*o.z^2*o.a₂^2*m.shift^2*m.pressure/1768
      -19845*o.z^2*o.a₂^2*m.mix*m.pressure/1768
      +7587*o.z^2*o.a₂*m.pressure^2/6545
      +10773*o.z^2*o.a₂*m.pressure*m.g/3400
      +6615*o.z^2*m.shift^4*m.pressure/272
      +19845*o.z^2*m.shift^2*m.mix*m.pressure/272
      +6615*o.z^2*m.mix^2*m.pressure/272
      +105*o.z*o.f₃^2*m.shift*m.pressure/68
      -399*o.z*o.f₃*o.g₃*o.a₂*m.pressure/170
      -735*o.z*o.g₃^2*m.shift*m.pressure/136
      +105*o.z*o.j₆*m.shift*m.pressure/136
      +441*o.z*o.a₂^3*m.shift*m.pressure/2431
      +2079*o.z*o.a₂*m.shift^3*m.pressure/136
      +2079*o.z*o.a₂*m.shift*m.mix*m.pressure/68
      +1539*o.z*m.shift*m.pressure^2/2992
      -189*o.z*m.shift*m.pressure*m.g/34+399*o.f₃^2*o.a₂*m.pressure/1700
      +105*o.f₃*o.g₃*m.shift*m.pressure/68-399*o.g₃^2*o.a₂*m.pressure/680
      +399*o.j₆*o.a₂*m.pressure/3400-33227*o.a₂^7/2450448
      +965*o.a₂^4*m.pressure/77792+3969*o.a₂^2*m.shift^2*m.pressure/3536
      +3969*o.a₂^2*m.mix*m.pressure/3536+2331*o.a₂*m.pressure^2/7480
      -3591*o.a₂*m.pressure*m.g/3400-315*m.shift^4*m.pressure/272
      -945*m.shift^2*m.mix*m.pressure/272-315*m.mix^2*m.pressure/272 := by
  rw [l.d_step]
  norm_num [l.a14]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
