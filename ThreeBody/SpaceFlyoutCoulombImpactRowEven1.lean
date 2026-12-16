module

public import ThreeBody.SpaceFlyoutCoulombImpactRowOddEnd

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
lemma i6 : v₀.i 6 = 0 := by
  rw [l.i_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.f4,l.coreF3,l.f2,l.f1,l.tiltF1,l.tiltF2,
    l.tiltF3,l.g2,l.g1,l.recoilF1,l.recoilF2,l.recoilF3,l.recoilF4,l.d1,outerF1,
    outerF2,outerF3,outerF4,l.e1]

lemma e6 : v₀.e 6 =
    9*o.z^3*m.pressure/14+23*o.z*o.a₂^3/84+33*o.z*m.pressure/14 := by
  rw [l.e_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.i6,l.coreF6,l.tiltF6,l.coreF1,l.coreF2,l.b4,l.coreF3,
    l.coreF4,l.b2,l.b1,l.tiltF1,l.tiltF2,l.tiltF3,l.c2,l.c1]
  ring

lemma f6 : v₀.f 6 = -3*o.z*m.g := by
  rw [l.f_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.i6,l.recoilF6,l.outerF6,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.a1,outerF1,outerF2,outerF3,outerF4,l.b1]
  ring

lemma b6 : v₀.b 6 =
    3*o.z^3*m.pressure/28+23*o.z*o.a₂^3/504+11*o.z*m.pressure/28-o.z*m.g/2 := by
  rw [l.b_step (by decide)]
  norm_num [l.e6,l.f6]
  ring

lemma sqDiff8 : v₀.sqDiff m 8 =
    3*o.z^3*m.pressure/14+23*o.z*o.a₂^3/252+11*o.z*m.pressure/14-o.z*m.g
      -o.a₂^2*m.shift/28 := by
  rw [Rows.sqDiff]
  norm_num [offset,l.a4,l.b6]
  ring

set_option maxHeartbeats 1400000 in
lemma drift8 : v₀.drift m 8 =
    -315*o.z^4*m.shift^3/8-315*o.z^4*m.shift*m.mix/4
      -105*o.z^3*o.a₂*m.shift^2/4-105*o.z^3*o.a₂*m.mix/4
      -9*o.z^3*m.pressure/28-15*o.z^2*o.a₂^2*m.shift/56
      +105*o.z^2*m.shift^3/4+105*o.z^2*m.shift*m.mix/2-35*o.z*o.g₃^2/6
      +5*o.z*o.j₆/6-23*o.z*o.a₂^3/168+45*o.z*o.a₂*m.shift^2/4
      +45*o.z*o.a₂*m.mix/4-33*o.z*m.pressure/28-6*o.z*m.g+5*o.f₃*o.g₃/3
      +3*o.a₂^2*m.shift/56-15*m.shift^3/8-15*m.shift*m.mix/4 := by
  rw [l.drift_step (by decide)]
  norm_num [Rows.adjustDiff,correction,Finset.sum_range_succ,l.sqDiff8,l.sqMean1,l.sqMean2,
    l.sqMean3,l.drift5,l.sqMean4,l.drift4,l.drift3,l.sqMean6,l.drift2,l.drift1,
    sqDiff1,l.sqDiff2,l.mean6,l.sqDiff3,l.sqDiff4,l.mean4,l.sqDiff5,l.mean3,l.mean2,
    l.mean1,l.drift6,l.sqDiff6]
  ring

lemma sqMean9 : v₀.sqMean m 9 = -o.g₃*m.g/9 := by
  rw [Rows.sqMean]
  norm_num [offset,l.c9,l.a5]

lemma mean9 : v₀.mean m 9 =
    -105*o.z^3*o.g₃*m.shift*m.mix/2+35*o.z^2*o.f₃*m.shift*m.mix/2
      -35*o.z^2*o.g₃*o.a₂*m.mix/2+5*o.z*o.f₃*o.a₂*m.mix
      +35*o.z*o.g₃*m.shift*m.mix/2-5*o.f₃*m.shift*m.mix/2-35*o.g₃^3/54
      +5*o.g₃*o.j₆/18+5*o.g₃*o.a₂*m.mix/2-7*o.g₃*m.g/3 := by
  rw [l.mean_step (by decide)]
  norm_num [Rows.adjustMean,correction,Finset.sum_range_succ,l.sqMean9,l.sqMean1,l.sqMean2,
    l.sqMean3,l.mean6,l.mean5,l.sqMean5,l.sqMean6,l.mean3,l.mean2,l.mean1,sqDiff1,
    l.sqDiff2,l.drift7,l.sqDiff3,l.sqDiff4,l.drift5,l.sqDiff5,l.drift4,l.drift3,
    l.sqDiff7,l.drift2,l.drift1]
  ring

lemma d10 : v₀.d 10 =
    1575*o.z^4*m.shift^2*m.pressure/104+1575*o.z^4*m.mix*m.pressure/104
      +1575*o.z^3*o.a₂*m.shift*m.pressure/143
      +375*o.z^2*o.a₂^2*m.pressure/8008-675*o.z^2*m.shift^2*m.pressure/52
      -675*o.z^2*m.mix*m.pressure/52-945*o.z*o.a₂*m.shift*m.pressure/143
      -6065*o.a₂^5/252252-125*o.a₂^2*m.pressure/8008
      +135*m.shift^2*m.pressure/104+135*m.mix*m.pressure/104 := by
  rw [l.d_step]
  norm_num [l.a10]
  ring

lemma p10 : v₀.p 10 =
    -945*o.z^4*m.shift^2*m.pressure/208-945*o.z^4*m.mix*m.pressure/208
      +4995*o.z^3*o.a₂*m.shift*m.pressure/1144
      -1665*o.z^2*o.a₂^2*m.pressure/286+405*o.z^2*m.shift^2*m.pressure/104
      +405*o.z^2*m.mix*m.pressure/104
      -2997*o.z*o.a₂*m.shift*m.pressure/1144-106831*o.a₂^5/48048
      +555*o.a₂^2*m.pressure/286-81*m.shift^2*m.pressure/208
      -81*m.mix*m.pressure/208 := by
  rw [l.first_cube (by decide)]
  norm_num [correction,Finset.sum_range_succ,l.a10,l.a1,l.a₂,l.p8,l.a3,l.a4,l.p6,l.a5,l.a6,l.p4,
    l.p3,l.a8,l.p2,l.p1]
  ring

lemma coreF10 : v₀.coreF m 10 =
    945*o.z^4*m.shift^2*m.pressure/104+945*o.z^4*m.mix*m.pressure/104
      -4995*o.z^3*o.a₂*m.shift*m.pressure/572
      +1665*o.z^2*o.a₂^2*m.pressure/143-3915*o.z^2*m.shift^2*m.pressure/52
      -3915*o.z^2*m.mix*m.pressure/52-4725*o.z*o.a₂*m.shift*m.pressure/572
      +106831*o.a₂^5/24024-555*o.a₂^2*m.pressure/143
      +1485*m.shift^2*m.pressure/104+1485*m.mix*m.pressure/104 := by
  rw [l.diagonal (by decide)]
  norm_num [l.a10,l.low10]
  ring

lemma sqMean10 : v₀.sqMean m 10 =
    3*o.z^2*m.mix*m.pressure/2-81*o.z^2*m.mix*m.g/70-o.a₂^3*m.mix/63
      -m.mix*m.pressure/2+27*m.mix*m.g/70 := by
  rw [Rows.sqMean]
  norm_num [offset,l.c10,l.a6]
  ring

set_option maxHeartbeats 1400000 in
lemma mean10 : v₀.mean m 10 =
    693*o.z^5*m.shift^3*m.mix/8+693*o.z^5*m.shift*m.mix^2/4
      +315*o.z^4*o.a₂*m.shift^2*m.mix/4+315*o.z^4*o.a₂*m.mix^2/4
      +45*o.z^4*m.mix*m.pressure/28+15*o.z^3*o.a₂^2*m.shift*m.mix/2
      -315*o.z^3*m.shift^3*m.mix/4-315*o.z^3*m.shift*m.mix^2/2
      +105*o.z^2*o.g₃^2*m.mix/4-35*o.z^2*o.j₆*m.mix/12
      -5*o.z^2*o.a₂^3*m.mix/42-105*o.z^2*o.a₂*m.shift^2*m.mix/2
      -105*o.z^2*o.a₂*m.mix^2/2+51*o.z^2*m.mix*m.pressure/14
      +717*o.z^2*m.mix*m.g/35-35*o.z*o.f₃*o.g₃*m.mix/3
      -45*o.z*o.a₂^2*m.shift*m.mix/14+105*o.z*m.shift^3*m.mix/8
      +105*o.z*m.shift*m.mix^2/4+5*o.f₃^2*m.mix/6-35*o.g₃^2*m.mix/12
      +5*o.j₆*m.mix/12+o.a₂^3*m.mix/42+15*o.a₂*m.shift^2*m.mix/4
      +15*o.a₂*m.mix^2/4+3*m.mix*m.pressure/4-303*m.mix*m.g/70 := by
  rw [l.mean_step (by decide)]
  norm_num [Rows.adjustMean,correction,Finset.sum_range_succ,l.sqMean10,l.sqMean1,l.sqMean2,
    l.sqMean3,l.mean7,l.sqMean4,l.mean6,l.mean5,l.sqMean6,l.mean4,l.sqMean7,l.mean2,
    l.mean1,sqDiff1,l.sqDiff2,l.drift8,l.sqDiff3,l.sqDiff4,l.drift6,l.sqDiff5,
    l.drift5,l.sqDiff6,l.drift4,l.drift3,l.sqDiff8,l.drift2,l.drift1]
  ring

set_option maxHeartbeats 1400000 in
lemma tiltF12 : v₀.tiltF m 12 =
    2835*o.z^4*m.shift^3*m.pressure/8+2835*o.z^4*m.shift*m.mix*m.pressure/4
      +945*o.z^3*o.a₂*m.shift^2*m.pressure/4
      +945*o.z^3*o.a₂*m.mix*m.pressure/4+81*o.z^3*m.pressure^2/28
      +135*o.z^2*o.a₂^2*m.shift*m.pressure/56
      -945*o.z^2*m.shift^3*m.pressure/4
      -945*o.z^2*m.shift*m.mix*m.pressure/2+105*o.z*o.g₃^2*m.pressure/2
      -15*o.z*o.j₆*m.pressure/2+69*o.z*o.a₂^3*m.pressure/56
      -405*o.z*o.a₂*m.shift^2*m.pressure/4-405*o.z*o.a₂*m.mix*m.pressure/4
      +297*o.z*m.pressure^2/28+54*o.z*m.pressure*m.g
      -15*o.f₃*o.g₃*m.pressure-27*o.a₂^2*m.shift*m.pressure/56
      +135*m.shift^3*m.pressure/8+135*m.shift*m.mix*m.pressure/4 := by
  rw [l.tilt_step]
  norm_num [offset,l.drift8]
  ring

lemma h12 : v₀.h 12 =
    1575*o.z^4*o.a₂*m.shift^2*m.pressure/52
      +1575*o.z^4*o.a₂*m.mix*m.pressure/52+1053*o.z^4*m.pressure^2/196
      +9585*o.z^3*o.a₂^2*m.shift*m.pressure/2002
      +7473*o.z^2*o.a₂^3*m.pressure/4004
      -675*o.z^2*o.a₂*m.shift^2*m.pressure/26
      -675*o.z^2*o.a₂*m.mix*m.pressure/26+135*o.z^2*m.pressure^2/98
      -5751*o.z*o.a₂^2*m.shift*m.pressure/2002+3785975*o.a₂^6/7063056
      -2491*o.a₂^3*m.pressure/4004+135*o.a₂*m.shift^2*m.pressure/52
      +135*o.a₂*m.mix*m.pressure/52+9*m.pressure^2/4 := by
  rw [l.h_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.coreF2,l.d10,l.coreF3,l.coreF4,l.d8,l.coreF5,
    l.coreF6,l.d6,l.d5,l.coreF8,l.d4,l.d3,l.coreF10,l.d2,l.d1,l.tiltF1,l.tiltF2,
    l.tiltF3,l.tiltF4,l.tiltF5,l.tiltF6,l.e6,l.tiltF7,l.tiltF8,l.e4,l.e3,l.tiltF10,
    l.e2,l.e1]
  ring

set_option maxHeartbeats 1400000 in
lemma low12 : v₀.low m 12 =
    -4725*o.z^4*o.a₂*m.shift^2*m.pressure/208
      -4725*o.z^4*o.a₂*m.mix*m.pressure/208-135*o.z^4*m.pressure^2/16
      +19575*o.z^3*o.a₂^2*m.shift*m.pressure/2002
      -315*o.z^3*m.shift^3*m.pressure/2-315*o.z^3*m.shift*m.mix*m.pressure
      -238115*o.z^2*o.a₂^3*m.pressure/16016
      -4995*o.z^2*o.a₂*m.shift^2*m.pressure/104
      -4995*o.z^2*o.a₂*m.mix*m.pressure/104+45*o.z^2*m.pressure^2/8
      -1701*o.z*o.a₂^2*m.shift*m.pressure/572
      +135*o.z*m.shift^3*m.pressure/2+135*o.z*m.shift*m.mix*m.pressure
      -15*o.g₃^2*m.pressure/2+3*o.j₆*m.pressure/2
      -381093253*o.a₂^6/84756672+238115*o.a₂^3*m.pressure/48048
      +2403*o.a₂*m.shift^2*m.pressure/208+2403*o.a₂*m.mix*m.pressure/208
      -15*m.pressure^2/16-27*m.pressure*m.g/2 := by
  rw [l.low_step]
  norm_num [offset,correction,Finset.sum_range_succ,l.mean6,l.drift6,l.a1,l.a₂,l.p10,l.a3,l.a4,
    l.p8,l.a5,l.a6,l.p6,l.p5,l.a8,l.p4,l.p3,l.a10,l.p2,l.p1]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
