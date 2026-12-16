module

public import ThreeBody.SpaceFlyoutCoulombImpactRowOddLow

/-! # Coefficient elimination for the signed contact signal -/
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
lemma d9 : v₀.d 9 =
    -135*o.z^2*o.g₃*m.pressure/28+27*o.z*o.f₃*m.pressure/14
      +27*o.g₃*m.pressure/28 := by
  rw [l.d_step]
  norm_num [l.a9]
  ring

lemma p9 : v₀.p 9 =
    45*o.z^2*o.g₃*m.pressure/28-9*o.z*o.f₃*m.pressure/14-9*o.g₃*m.pressure/28 := by
  rw [l.first_cube (by decide)]
  norm_num [correction,Finset.sum_range_succ,l.a9,l.a1,l.p7,l.a3,l.p5,l.a5,l.p3,l.a7,l.p1]
  ring

lemma coreF9 : v₀.coreF m 9 =
    -45*o.z^2*o.g₃*m.pressure/14+9*o.z*o.f₃*m.pressure/7
      +135*o.g₃*m.pressure/14 := by
  rw [l.diagonal (by decide)]
  norm_num [l.a9,l.low9]
  ring

lemma sqDiff9 : v₀.sqDiff m 9 = -o.f₃*o.a₂^2/14 := by
  rw [Rows.sqDiff]
  norm_num [offset,l.a5,l.b7]
  ring

lemma drift9 : v₀.drift m 9 =
    105*o.z^3*o.g₃*m.shift^2/2+105*o.z^3*o.g₃*m.mix/2
      -35*o.z^2*o.f₃*m.shift^2/2-35*o.z^2*o.f₃*m.mix/2
      +35*o.z^2*o.g₃*o.a₂*m.shift/2-5*o.z*o.f₃*o.a₂*m.shift
      -15*o.z*o.g₃*o.a₂^2/28-35*o.z*o.g₃*m.shift^2/2-35*o.z*o.g₃*m.mix/2
      +3*o.f₃*o.a₂^2/28+5*o.f₃*m.shift^2/2+5*o.f₃*m.mix/2
      -5*o.g₃*o.a₂*m.shift/2 := by
  rw [l.drift_step (by decide)]
  norm_num [Rows.adjustDiff,correction,Finset.sum_range_succ,l.sqDiff9,l.sqMean1,l.sqMean2,
    l.sqMean3,l.drift6,l.sqMean4,l.drift5,l.sqMean5,l.drift3,l.sqMean7,l.drift1,
    sqDiff1,l.sqDiff2,l.mean7,l.sqDiff3,l.mean5,l.sqDiff5,l.mean4,l.sqDiff6,l.mean3,
    l.mean2,l.mean1,l.drift7,l.sqDiff4,l.drift4,l.sqDiff7,l.drift2]
  ring

lemma tiltF11 : v₀.tiltF m 11 =
    -315*o.z^2*o.g₃*m.shift*m.pressure/2+45*o.z*o.f₃*m.shift*m.pressure
      -45*o.z*o.g₃*o.a₂*m.pressure/2+9*o.f₃*o.a₂*m.pressure/2
      +45*o.g₃*m.shift*m.pressure/2 := by
  rw [l.tilt_step]
  norm_num [offset,l.drift7]
  ring

lemma h11 : v₀.h 11 =
    -135*o.z^2*o.g₃*o.a₂*m.pressure/14+27*o.z*o.f₃*o.a₂*m.pressure/7
      +27*o.g₃*o.a₂*m.pressure/14 := by
  rw [l.h_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.coreF2,l.d9,l.coreF3,l.d7,l.coreF5,l.d5,
    l.coreF7,l.d3,l.coreF9,l.d2,l.d1,l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,l.tiltF5,
    l.tiltF6,l.e5,l.tiltF7,l.e3,l.tiltF9,l.e2,l.e1]
  ring

lemma low11 : v₀.low m 11 =
    225*o.z^2*o.g₃*o.a₂*m.pressure/28-45*o.z*o.f₃*o.a₂*m.pressure/14
      +45*o.z*o.g₃*m.shift*m.pressure-9*o.f₃*m.shift*m.pressure
      -45*o.g₃*o.a₂*m.pressure/28 := by
  rw [l.low_step]
  norm_num [offset,correction,Finset.sum_range_succ,l.mean5,l.drift5,l.a1,l.a₂,l.p9,l.a3,l.p7,
    l.a5,l.p5,l.a7,l.p3,l.a9,l.p2,l.p1]
  ring

lemma a11 : v₀.a 11 =
    -5*o.z^3*o.g₃*m.shift*m.pressure/2+15*o.z^2*o.f₃*m.shift*m.pressure/14
      -165*o.z^2*o.g₃*o.a₂*m.pressure/196+33*o.z*o.f₃*o.a₂*m.pressure/98
      +15*o.z*o.g₃*m.shift*m.pressure/14-3*o.f₃*m.shift*m.pressure/14
      +33*o.g₃*o.a₂*m.pressure/196 := by
  rw [l.a_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.h11,l.low11,l.tiltF11,l.coreF1,l.coreF2,l.a9,l.coreF3,
    l.a7,l.coreF5,l.a5,l.coreF7,l.a3,l.coreF9,l.a₂,l.a1,l.tiltF1,l.tiltF2,l.tiltF3,
    l.tiltF4,l.tiltF5,l.tiltF6,l.b5,l.tiltF7,l.tiltF8,l.b3,l.tiltF9,l.b2,l.b1]
  ring

lemma d11 : v₀.d 11 =
    -55*o.z^3*o.g₃*m.shift*m.pressure/4+165*o.z^2*o.f₃*m.shift*m.pressure/28
      -1815*o.z^2*o.g₃*o.a₂*m.pressure/392
      +363*o.z*o.f₃*o.a₂*m.pressure/196+165*o.z*o.g₃*m.shift*m.pressure/28
      -33*o.f₃*m.shift*m.pressure/28+363*o.g₃*o.a₂*m.pressure/392 := by
  rw [l.d_step]
  norm_num [l.a11]
  ring

lemma p11 : v₀.p 11 =
    15*o.z^3*o.g₃*m.shift*m.pressure/4-45*o.z^2*o.f₃*m.shift*m.pressure/28
      -135*o.z^2*o.g₃*o.a₂*m.pressure/49+54*o.z*o.f₃*o.a₂*m.pressure/49
      -45*o.z*o.g₃*m.shift*m.pressure/28+9*o.f₃*m.shift*m.pressure/28
      +27*o.g₃*o.a₂*m.pressure/49 := by
  rw [l.first_cube (by decide)]
  norm_num [correction,Finset.sum_range_succ,l.a11,l.a1,l.a₂,l.p9,l.a3,l.p7,l.a5,l.p5,l.a7,l.p3,
    l.a9,l.p2,l.p1]
  ring

lemma coreF11 : v₀.coreF m 11 =
    -15*o.z^3*o.g₃*m.shift*m.pressure/2+45*o.z^2*o.f₃*m.shift*m.pressure/14
      +270*o.z^2*o.g₃*o.a₂*m.pressure/49-108*o.z*o.f₃*o.a₂*m.pressure/49
      +675*o.z*o.g₃*m.shift*m.pressure/14-135*o.f₃*m.shift*m.pressure/14
      -54*o.g₃*o.a₂*m.pressure/49 := by
  rw [l.diagonal (by decide)]
  norm_num [l.a11,l.low11]
  ring

lemma sqMean11 : v₀.sqMean m 11 = 0 := by
  rw [Rows.sqMean]
  norm_num [offset,l.c11,l.a7]

lemma mean11 : v₀.mean m 11 =
    -1155*o.z^4*o.g₃*m.shift^2*m.mix/8-1155*o.z^4*o.g₃*m.mix^2/8
      +105*o.z^3*o.f₃*m.shift^2*m.mix/2+105*o.z^3*o.f₃*m.mix^2/2
      -315*o.z^3*o.g₃*o.a₂*m.shift*m.mix/4
      +105*o.z^2*o.f₃*o.a₂*m.shift*m.mix/4-5*o.z^2*o.g₃*o.a₂^2*m.mix/8
      +315*o.z^2*o.g₃*m.shift^2*m.mix/4+315*o.z^2*o.g₃*m.mix^2/4
      +5*o.z*o.f₃*o.a₂^2*m.mix/28-35*o.z*o.f₃*m.shift^2*m.mix/2
      -35*o.z*o.f₃*m.mix^2/2+105*o.z*o.g₃*o.a₂*m.shift*m.mix/4
      -15*o.f₃*o.a₂*m.shift*m.mix/4+5*o.g₃*o.a₂^2*m.mix/56
      -35*o.g₃*m.shift^2*m.mix/8-35*o.g₃*m.mix^2/8 := by
  rw [l.mean_step (by decide)]
  norm_num [Rows.adjustMean,correction,Finset.sum_range_succ,l.sqMean11,l.sqMean1,l.sqMean2,
    l.sqMean3,l.mean8,l.sqMean4,l.mean7,l.sqMean5,l.mean5,l.sqMean7,l.sqMean8,
    l.mean3,l.mean2,l.mean1,sqDiff1,l.sqDiff2,l.drift9,l.sqDiff3,l.sqDiff4,l.drift7,
    l.sqDiff5,l.drift6,l.sqDiff6,l.drift5,l.sqDiff7,l.drift4,l.drift3,l.sqDiff9,
    l.drift2,l.drift1]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
