module

public import ThreeBody.SpaceFlyoutCoulombImpactRowEighteen3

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
lemma i9 : v₀.i 9 =
    9*o.z^2*o.f₃*m.pressure/14+27*o.z*o.g₃*m.pressure/7+23*o.f₃*o.a₂^3/84
      -3*o.f₃*m.pressure/2 := by
  rw [l.i_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.coreF2,l.f7,l.coreF3,l.coreF4,l.f5,l.f4,
    l.coreF6,l.f₃,l.f2,l.f1,l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,l.g4,l.tiltF6,l.g₃,
    l.g2,l.g1,l.recoilF1,l.recoilF2,l.recoilF3,l.recoilF4,l.recoilF5,l.d3,
    l.recoilF7,l.d1,outerF1,outerF2,outerF3,outerF4,outerF5,l.e3,l.outerF7,l.e1]
  ring

lemma e9 : v₀.e 9 =
    -9*o.z^3*o.g₃*m.pressure/28+12*o.z^2*o.f₃*m.pressure/35
      -27*o.z*o.g₃*m.pressure/20+23*o.f₃*o.a₂^3/252+2*o.f₃*m.pressure/5 := by
  rw [l.e_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.i9,l.coreF9,l.tiltF9,l.coreF1,l.coreF2,l.b7,l.coreF3,
    l.coreF4,l.b5,l.coreF5,l.coreF6,l.b3,l.coreF7,l.b1,l.tiltF1,l.tiltF2,l.tiltF3,
    l.tiltF4,l.c4,l.tiltF6,l.c3,l.c2,l.c1]
  ring

lemma f9 : v₀.f 9 =
    3*o.z^2*o.f₃*m.pressure/28+9*o.z*o.g₃*m.pressure/14+3*o.z*o.g₃*m.g/2
      +23*o.f₃*o.a₂^3/504-o.f₃*m.pressure/4-o.f₃*m.g/2 := by
  rw [l.f_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.i9,l.recoilF9,l.outerF9,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.recoilF5,l.a3,l.recoilF7,l.a1,outerF1,outerF2,outerF3,
    outerF4,outerF5,l.outerF6,l.b3,l.outerF7,l.b1]
  ring

lemma b9 : v₀.b 9 =
    -o.z^3*o.g₃*m.pressure/28+o.z^2*o.f₃*m.pressure/20
      -11*o.z*o.g₃*m.pressure/140+o.z*o.g₃*m.g/6+23*o.f₃*o.a₂^3/1512
      +o.f₃*m.pressure/60-o.f₃*m.g/18 := by
  rw [l.b_step (by decide)]
  norm_num [l.e9,l.f9]
  ring

lemma sqDiff11 : v₀.sqDiff m 11 =
    -o.z^3*o.g₃*m.pressure/14+o.z^2*o.f₃*m.pressure/10
      -11*o.z*o.g₃*m.pressure/70+o.z*o.g₃*m.g/3+23*o.f₃*o.a₂^3/756
      +o.f₃*m.pressure/30-o.f₃*m.g/9 := by
  rw [Rows.sqDiff]
  norm_num [offset,l.a7,l.b9]
  ring

set_option maxHeartbeats 1400000 in
lemma drift11 : v₀.drift m 11 =
    1155*o.z^4*o.g₃*m.shift^3/8+1155*o.z^4*o.g₃*m.shift*m.mix/4
      -105*o.z^3*o.f₃*m.shift^3/2-105*o.z^3*o.f₃*m.shift*m.mix
      +315*o.z^3*o.g₃*o.a₂*m.shift^2/4+315*o.z^3*o.g₃*o.a₂*m.mix/4
      +9*o.z^3*o.g₃*m.pressure/14-105*o.z^2*o.f₃*o.a₂*m.shift^2/4
      -105*o.z^2*o.f₃*o.a₂*m.mix/4-3*o.z^2*o.f₃*m.pressure/20
      +5*o.z^2*o.g₃*o.a₂^2*m.shift/8-315*o.z^2*o.g₃*m.shift^3/4
      -315*o.z^2*o.g₃*m.shift*m.mix/2-5*o.z*o.f₃*o.a₂^2*m.shift/28
      +35*o.z*o.f₃*m.shift^3/2+35*o.z*o.f₃*m.shift*m.mix+35*o.z*o.g₃^3/6
      -35*o.z*o.g₃*o.j₆/18+115*o.z*o.g₃*o.a₂^3/504
      -105*o.z*o.g₃*o.a₂*m.shift^2/4-105*o.z*o.g₃*o.a₂*m.mix/4
      +11*o.z*o.g₃*m.pressure/5+41*o.z*o.g₃*m.g/3-35*o.f₃*o.g₃^2/18
      +5*o.f₃*o.j₆/18-23*o.f₃*o.a₂^3/504+15*o.f₃*o.a₂*m.shift^2/4
      +15*o.f₃*o.a₂*m.mix/4-o.f₃*m.pressure/20-7*o.f₃*m.g/3
      -5*o.g₃*o.a₂^2*m.shift/56+35*o.g₃*m.shift^3/8
      +35*o.g₃*m.shift*m.mix/4 := by
  rw [l.drift_step (by decide)]
  norm_num [Rows.adjustDiff,correction,Finset.sum_range_succ,l.sqDiff11,l.sqMean1,l.sqMean2,
    l.sqMean3,l.drift8,l.sqMean4,l.drift7,l.sqMean5,l.sqMean6,l.drift5,l.sqMean7,
    l.drift3,l.sqMean9,l.drift2,l.drift1,sqDiff1,l.sqDiff2,l.mean9,l.sqDiff3,
    l.sqDiff4,l.mean7,l.sqDiff5,l.mean6,l.mean5,l.sqDiff7,l.mean4,l.sqDiff8,l.mean3,
    l.mean2,l.mean1,l.drift9,l.drift6,l.sqDiff6,l.drift4,l.sqDiff9]
  ring

set_option maxHeartbeats 1400000 in
lemma d13 : v₀.d 13 =
    -12285*o.z^4*o.g₃*m.shift^2*m.pressure/352
      -12285*o.z^4*o.g₃*m.mix*m.pressure/352
      +1365*o.z^3*o.f₃*m.shift^2*m.pressure/88
      +1365*o.z^3*o.f₃*m.mix*m.pressure/88
      -845*o.z^3*o.g₃*o.a₂*m.shift*m.pressure/44
      +2535*o.z^2*o.f₃*o.a₂*m.shift*m.pressure/308
      -975*o.z^2*o.g₃*o.a₂^2*m.pressure/8624
      +4095*o.z^2*o.g₃*m.shift^2*m.pressure/176
      +4095*o.z^2*o.g₃*m.mix*m.pressure/176
      +195*o.z*o.f₃*o.a₂^2*m.pressure/4312
      -585*o.z*o.f₃*m.shift^2*m.pressure/88
      -585*o.z*o.f₃*m.mix*m.pressure/88
      +2535*o.z*o.g₃*o.a₂*m.shift*m.pressure/308
      -507*o.f₃*o.a₂*m.shift*m.pressure/308
      +195*o.g₃*o.a₂^2*m.pressure/8624-585*o.g₃*m.shift^2*m.pressure/352
      -585*o.g₃*m.mix*m.pressure/352 := by
  rw [l.d_step]
  norm_num [l.a13]
  ring

set_option maxHeartbeats 1400000 in
lemma p13 : v₀.p 13 =
    2835*o.z^4*o.g₃*m.shift^2*m.pressure/352
      +2835*o.z^4*o.g₃*m.mix*m.pressure/352
      -315*o.z^3*o.f₃*m.shift^2*m.pressure/88
      -315*o.z^3*o.f₃*m.mix*m.pressure/88
      -435*o.z^3*o.g₃*o.a₂*m.shift*m.pressure/88
      +1305*o.z^2*o.f₃*o.a₂*m.shift*m.pressure/616
      +2025*o.z^2*o.g₃*o.a₂^2*m.pressure/539
      -945*o.z^2*o.g₃*m.shift^2*m.pressure/176
      -945*o.z^2*o.g₃*m.mix*m.pressure/176
      -810*o.z*o.f₃*o.a₂^2*m.pressure/539
      +135*o.z*o.f₃*m.shift^2*m.pressure/88
      +135*o.z*o.f₃*m.mix*m.pressure/88
      +1305*o.z*o.g₃*o.a₂*m.shift*m.pressure/616
      -261*o.f₃*o.a₂*m.shift*m.pressure/616-405*o.g₃*o.a₂^2*m.pressure/539
      +135*o.g₃*m.shift^2*m.pressure/352+135*o.g₃*m.mix*m.pressure/352 := by
  rw [l.first_cube (by decide)]
  norm_num [correction,Finset.sum_range_succ,l.a13,l.a1,l.a₂,l.p11,l.a3,l.a4,l.p9,l.a5,l.p7,
    l.a7,l.p5,l.a9,l.p4,l.p3,l.a11,l.p2,l.p1]
  ring

set_option maxHeartbeats 1400000 in
lemma coreF13 : v₀.coreF m 13 =
    -2835*o.z^4*o.g₃*m.shift^2*m.pressure/176
      -2835*o.z^4*o.g₃*m.mix*m.pressure/176
      +315*o.z^3*o.f₃*m.shift^2*m.pressure/44
      +315*o.z^3*o.f₃*m.mix*m.pressure/44
      +435*o.z^3*o.g₃*o.a₂*m.shift*m.pressure/44
      -1305*o.z^2*o.f₃*o.a₂*m.shift*m.pressure/308
      -4050*o.z^2*o.g₃*o.a₂^2*m.pressure/539
      +14805*o.z^2*o.g₃*m.shift^2*m.pressure/88
      +14805*o.z^2*o.g₃*m.mix*m.pressure/88
      +1620*o.z*o.f₃*o.a₂^2*m.pressure/539
      -2115*o.z*o.f₃*m.shift^2*m.pressure/44
      -2115*o.z*o.f₃*m.mix*m.pressure/44
      +5625*o.z*o.g₃*o.a₂*m.shift*m.pressure/308
      -1125*o.f₃*o.a₂*m.shift*m.pressure/308
      +810*o.g₃*o.a₂^2*m.pressure/539-4095*o.g₃*m.shift^2*m.pressure/176
      -4095*o.g₃*m.mix*m.pressure/176 := by
  rw [l.diagonal (by decide)]
  norm_num [l.a13,l.low13]
  ring

lemma sqMean13 : v₀.sqMean m 13 =
    -15*o.z^2*o.g₃*m.mix*m.pressure/14+135*o.z^2*o.g₃*m.mix*m.g/182
      +3*o.z*o.f₃*m.mix*m.pressure/7-27*o.z*o.f₃*m.mix*m.g/91
      +3*o.g₃*m.mix*m.pressure/14-27*o.g₃*m.mix*m.g/182 := by
  rw [Rows.sqMean]
  norm_num [offset,l.c13,l.a9]
  ring

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1400000 in
lemma mean13 : v₀.mean m 13 =
    -3003*o.z^5*o.g₃*m.shift^3*m.mix/8-3003*o.z^5*o.g₃*m.shift*m.mix^2/4
      +1155*o.z^4*o.f₃*m.shift^3*m.mix/8+1155*o.z^4*o.f₃*m.shift*m.mix^2/4
      -1155*o.z^4*o.g₃*o.a₂*m.shift^2*m.mix/4
      -1155*o.z^4*o.g₃*o.a₂*m.mix^2/4-30*o.z^4*o.g₃*m.mix*m.pressure/7
      +105*o.z^3*o.f₃*o.a₂*m.shift^2*m.mix+105*o.z^3*o.f₃*o.a₂*m.mix^2
      +9*o.z^3*o.f₃*m.mix*m.pressure/7
      -45*o.z^3*o.g₃*o.a₂^2*m.shift*m.mix/2
      +1155*o.z^3*o.g₃*m.shift^3*m.mix/4+1155*o.z^3*o.g₃*m.shift*m.mix^2/2
      +15*o.z^2*o.f₃*o.a₂^2*m.shift*m.mix/2
      -315*o.z^2*o.f₃*m.shift^3*m.mix/4-315*o.z^2*o.f₃*m.shift*m.mix^2/2
      -385*o.z^2*o.g₃^3*m.mix/12+35*o.z^2*o.g₃*o.j₆*m.mix/4
      +5*o.z^2*o.g₃*o.a₂^3*m.mix/18+315*o.z^2*o.g₃*o.a₂*m.shift^2*m.mix/2
      +315*o.z^2*o.g₃*o.a₂*m.mix^2/2-67*o.z^2*o.g₃*m.mix*m.pressure/7
      -16336*o.z^2*o.g₃*m.mix*m.g/273+35*o.z*o.f₃*o.g₃^2*m.mix/2
      -35*o.z*o.f₃*o.j₆*m.mix/18-5*o.z*o.f₃*o.a₂^3*m.mix/63
      -35*o.z*o.f₃*o.a₂*m.shift^2*m.mix-35*o.z*o.f₃*o.a₂*m.mix^2
      +11*o.z*o.f₃*m.mix*m.pressure/7+3989*o.z*o.f₃*m.mix*m.g/273
      +15*o.z*o.g₃*o.a₂^2*m.shift*m.mix/2-315*o.z*o.g₃*m.shift^3*m.mix/8
      -315*o.z*o.g₃*m.shift*m.mix^2/4-35*o.f₃^2*o.g₃*m.mix/18
      -15*o.f₃*o.a₂^2*m.shift*m.mix/14+35*o.f₃*m.shift^3*m.mix/8
      +35*o.f₃*m.shift*m.mix^2/4+35*o.g₃^3*m.mix/12-35*o.g₃*o.j₆*m.mix/36
      -5*o.g₃*o.a₂^3*m.mix/126-35*o.g₃*o.a₂*m.shift^2*m.mix/4
      -35*o.g₃*o.a₂*m.mix^2/4-11*o.g₃*m.mix*m.pressure/7
      +2599*o.g₃*m.mix*m.g/273 := by
  rw [l.mean_step (by decide)]
  norm_num [Rows.adjustMean,correction,Finset.sum_range_succ,l.sqMean13,l.sqMean1,l.sqMean2,
    l.sqMean3,l.mean10,l.sqMean4,l.mean9,l.sqMean5,l.sqMean6,l.mean7,l.sqMean7,
    l.mean5,l.sqMean9,l.mean4,l.sqMean10,l.mean3,l.mean2,l.mean1,sqDiff1,l.sqDiff2,
    l.drift11,l.sqDiff3,l.sqDiff4,l.drift9,l.sqDiff5,l.drift8,l.sqDiff6,l.drift7,
    l.sqDiff7,l.drift6,l.sqDiff8,l.drift5,l.sqDiff9,l.drift4,l.drift3,l.sqDiff11,
    l.drift2,l.drift1]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
