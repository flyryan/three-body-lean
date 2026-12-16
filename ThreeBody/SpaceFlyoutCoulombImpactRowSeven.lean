module

public import ThreeBody.SpaceFlyoutCoulombImpactRowFive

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
lemma tiltF7 : v₀.tiltF m 7 = 0 := by
  rw [l.tilt_step]
  norm_num [offset,l.drift3]

lemma recoilF7 : v₀.recoilF m 7 = 0 := by
  rw [l.recoil_step]
  norm_num [offset]

lemma outerF7 : v₀.outerF m 7 = 0 := by
  rw [outer_step]
  norm_num [offset,l.mean1]

lemma h7 : v₀.h 7 = 0 := by
  rw [l.h_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.d5,l.coreF3,l.d3,l.coreF5,l.d1,l.tiltF1,
    l.tiltF2,l.tiltF3,l.e3,l.tiltF5,l.e1]

lemma j7 : v₀.j 7 = 0 := by
  rw [l.j_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.recoilF1,l.recoilF2,l.recoilF3,l.recoilF4,l.f2,l.f1,
    outerF1,outerF2,outerF3,outerF4,l.g2,l.g1]

lemma low7 : v₀.low m 7 = 0 := by
  rw [l.low_step]
  norm_num [offset,correction,Finset.sum_range_succ,l.mean1,l.drift1,l.a1,l.p5,l.a3,l.p3,l.a5,
    l.p1]

lemma a7 : v₀.a 7 = 0 := by
  rw [l.a_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.h7,l.low7,l.tiltF7,l.coreF1,l.a5,l.coreF3,l.a3,l.coreF5,
    l.a1,l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,l.tiltF5,l.b1]

lemma d7 : v₀.d 7 = 0 := by
  rw [l.d_step]
  norm_num [l.a7]

lemma p7 : v₀.p 7 = 0 := by
  rw [l.first_cube (by decide)]
  norm_num [correction,Finset.sum_range_succ,l.a7,l.a1,l.p5,l.a3,l.p3,l.a5,l.p1]

lemma coreF7 : v₀.coreF m 7 = 0 := by
  rw [l.diagonal (by decide)]
  norm_num [l.a7,l.low7]

lemma g7 : v₀.g 7 = 0 := by
  rw [l.g_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.j7,l.recoilF7,l.outerF7,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.recoilF5,l.b1,outerF1,outerF2,outerF3,outerF4,l.c2,l.c1]

lemma c7 : v₀.c 7 = 0 := by
  rw [l.c_step (by decide)]
  norm_num [l.g7]

lemma sqMean7 : v₀.sqMean m 7 = 0 := by
  rw [Rows.sqMean]
  norm_num [offset,l.c7,l.a3]

lemma mean7 : v₀.mean m 7 =
    -35*o.z^2*o.g₃*m.mix/2+5*o.z*o.f₃*m.mix+5*o.g₃*m.mix/2 := by
  rw [l.mean_step (by decide)]
  norm_num [Rows.adjustMean,correction,Finset.sum_range_succ,l.sqMean7,l.sqMean1,l.sqMean2,
    l.sqMean3,l.mean4,l.sqMean4,l.mean3,l.mean2,l.mean1,sqDiff1,l.sqDiff2,l.drift5,
    l.sqDiff3,l.drift3,l.sqDiff5,l.drift2,l.drift1]
  ring

lemma tiltF8 : v₀.tiltF m 8 =
    135*o.z^2*m.shift*m.pressure/2+27*o.z*o.a₂*m.pressure/2
      -27*m.shift*m.pressure/2 := by
  rw [l.tilt_step]
  norm_num [offset,l.drift4]
  ring

lemma recoilF8 : v₀.recoilF m 8 = 0 := by
  rw [l.recoil_step]
  norm_num [offset,l.drift₀]

lemma outerF8 : v₀.outerF m 8 = 0 := by
  rw [outer_step]
  norm_num [offset,l.mean2]

lemma h8 : v₀.h 8 =
    9*o.z^2*o.a₂*m.pressure+215*o.a₂^4/294-3*o.a₂*m.pressure := by
  rw [l.h_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.coreF2,l.d6,l.coreF3,l.coreF4,l.d4,l.d3,
    l.coreF6,l.d2,l.d1,l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,l.e3,l.tiltF6,l.e2,l.e1]
  ring

lemma j8 : v₀.j 8 = 0 := by
  rw [l.j_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.recoilF1,l.recoilF2,l.recoilF3,l.recoilF4,l.recoilF5,
    l.f2,l.f1,outerF1,outerF2,outerF3,outerF4,outerF5,l.g2,l.g1]

lemma low8 : v₀.low m 8 =
    -45*o.z^2*o.a₂*m.pressure/4-27*o.z*m.shift*m.pressure-10205*o.a₂^4/2352
      +15*o.a₂*m.pressure/4 := by
  rw [l.low_step]
  norm_num [offset,correction,Finset.sum_range_succ,l.mean2,l.drift2,l.a1,l.a₂,l.p6,l.a3,l.a4,
    l.p4,l.p3,l.a6,l.p2,l.p1]
  ring

lemma a8 : v₀.a 8 =
    45*o.z^3*m.shift*m.pressure/22+45*o.z^2*o.a₂*m.pressure/44
      -27*o.z*m.shift*m.pressure/22+215*o.a₂^4/25872-15*o.a₂*m.pressure/44 := by
  rw [l.a_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.h8,l.low8,l.tiltF8,l.coreF1,l.coreF2,l.a6,l.coreF3,
    l.coreF4,l.a4,l.a3,l.coreF6,l.a₂,l.a1,l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,
    l.tiltF5,l.tiltF6,l.b2,l.b1]
  ring

lemma d8 : v₀.d 8 =
    90*o.z^3*m.shift*m.pressure/11+45*o.z^2*o.a₂*m.pressure/11
      -54*o.z*m.shift*m.pressure/11+215*o.a₂^4/6468-15*o.a₂*m.pressure/11 := by
  rw [l.d_step]
  norm_num [l.a8]
  ring

lemma p8 : v₀.p 8 =
    -135*o.z^3*m.shift*m.pressure/44+45*o.z^2*o.a₂*m.pressure/11
      +81*o.z*m.shift*m.pressure/44+55805*o.a₂^4/25872
      -15*o.a₂*m.pressure/11 := by
  rw [l.first_cube (by decide)]
  norm_num [correction,Finset.sum_range_succ,l.a8,l.a1,l.a₂,l.p6,l.a3,l.a4,l.p4,l.p3,l.a6,l.p2,
    l.p1]
  ring

lemma coreF8 : v₀.coreF m 8 =
    135*o.z^3*m.shift*m.pressure/22-90*o.z^2*o.a₂*m.pressure/11
      -675*o.z*m.shift*m.pressure/22-55805*o.a₂^4/12936
      +30*o.a₂*m.pressure/11 := by
  rw [l.diagonal (by decide)]
  norm_num [l.a8,l.low8]
  ring

lemma g8 : v₀.g 8 = 0 := by
  rw [l.g_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.j8,l.recoilF8,l.outerF8,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.recoilF5,l.recoilF6,l.b1,outerF1,outerF2,outerF3,
    outerF4,outerF5,l.c2,l.c1]

lemma c8 : v₀.c 8 = 0 := by
  rw [l.c_step (by decide)]
  norm_num [l.g8]

lemma sqMean8 : v₀.sqMean m 8 = o.a₂^2*m.mix/28 := by
  rw [Rows.sqMean]
  norm_num [offset,l.c8,l.a4]
  ring

lemma mean8 : v₀.mean m 8 =
    315*o.z^4*m.shift^2*m.mix/8+315*o.z^4*m.mix^2/8
      +105*o.z^3*o.a₂*m.shift*m.mix/4+15*o.z^2*o.a₂^2*m.mix/56
      -105*o.z^2*m.shift^2*m.mix/4-105*o.z^2*m.mix^2/4
      -45*o.z*o.a₂*m.shift*m.mix/4-3*o.a₂^2*m.mix/56+15*m.shift^2*m.mix/8
      +15*m.mix^2/8 := by
  rw [l.mean_step (by decide)]
  norm_num [Rows.adjustMean,correction,Finset.sum_range_succ,l.sqMean8,l.sqMean1,l.sqMean2,
    l.mean5,l.sqMean4,l.mean4,l.sqMean5,l.mean2,l.mean1,sqDiff1,l.sqDiff2,l.drift6,
    l.sqDiff3,l.sqDiff4,l.drift4,l.drift3,l.sqDiff6,l.drift2,l.drift1]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
