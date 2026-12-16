module

public import ThreeBody.SpaceFlyoutCoulombImpactRowFour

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
lemma tiltF5 : v₀.tiltF m 5 = 0 := by
  rw [l.tilt_step]
  norm_num [offset,l.drift1]

lemma recoilF5 : v₀.recoilF m 5 = 0 := by
  rw [l.recoil_step]
  norm_num [offset]

omit l in
lemma outerF5 : v₀.outerF m 5 = 0 := by
  rw [outer_step]
  norm_num [offset]

lemma h5 : v₀.h 5 = 0 := by
  rw [l.h_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.d3,l.coreF3,l.d1,l.tiltF1,l.tiltF2,l.tiltF3,
    l.e1]

lemma j5 : v₀.j 5 = 0 := by
  rw [l.j_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.recoilF1,l.recoilF2,l.f2,l.f1,outerF1,outerF2,l.g2,l.g1]

lemma low5 : v₀.low m 5 = 0 := by
  rw [l.low_step]
  norm_num [offset,correction,Finset.sum_range_succ,l.a1,l.p3,l.a3,l.p1]

lemma a5 : v₀.a 5 = 0 := by
  rw [l.a_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.h5,l.low5,l.tiltF5,l.coreF1,l.a3,l.coreF3,l.a1,l.tiltF1,
    l.tiltF2,l.tiltF3,l.b1]

lemma d5 : v₀.d 5 = 0 := by
  rw [l.d_step]
  norm_num [l.a5]

lemma p5 : v₀.p 5 = 0 := by
  rw [l.first_cube (by decide)]
  norm_num [correction,Finset.sum_range_succ,l.a5,l.a1,l.p3,l.a3,l.p1]

lemma coreF5 : v₀.coreF m 5 = 0 := by
  rw [l.diagonal (by decide)]
  norm_num [l.a5,l.low5]

lemma g5 : v₀.g 5 = 0 := by
  rw [l.g_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.j5,l.recoilF5,outerF5,l.recoilF1,l.recoilF2,l.recoilF3,
    l.b1,outerF1,outerF2,l.c2,l.c1]

lemma c5 : v₀.c 5 = 0 := by
  rw [l.c_step (by decide)]
  norm_num [l.g5]

lemma sqMean5 : v₀.sqMean m 5 = 0 := by
  rw [Rows.sqMean]
  norm_num [offset,l.c5,l.a1]

lemma sqDiff5 : v₀.sqDiff m 5 = 2*o.f₃/3 := by
  rw [Rows.sqDiff]
  norm_num [offset,l.a1,l.b3]
  ring

lemma mean5 : v₀.mean m 5 = 0 := by
  rw [l.mean_step (by decide)]
  norm_num [Rows.adjustMean,correction,Finset.sum_range_succ,l.sqMean5,l.sqMean1,l.sqMean2,
    l.mean2,l.mean1,sqDiff1,l.drift3,l.sqDiff3,l.drift1]

lemma drift5 : v₀.drift m 5 = 5*o.z*o.g₃-o.f₃ := by
  rw [l.drift_step (by decide)]
  norm_num [Rows.adjustDiff,correction,Finset.sum_range_succ,l.sqDiff5,l.sqMean1,l.sqMean2,
    l.sqMean3,l.drift2,l.drift1,sqDiff1,l.sqDiff2,l.mean3,l.mean2,l.mean1,l.drift3,
    l.sqDiff3]
  ring

lemma tiltF6 : v₀.tiltF m 6 = 27*o.z*m.pressure := by
  rw [l.tilt_step]
  norm_num [offset,l.drift2]
  ring

lemma recoilF6 : v₀.recoilF m 6 = 0 := by
  rw [l.recoil_step]
  norm_num [offset]

lemma outerF6 : v₀.outerF m 6 = -9*m.g := by
  rw [outer_step]
  norm_num [offset,l.mean₀]

lemma h6 : v₀.h 6 = -6*o.a₂^3/7 := by
  rw [l.h_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.coreF2,l.d4,l.coreF3,l.coreF4,l.d2,l.d1,
    l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,l.e1]
  ring

lemma low6 : v₀.low m 6 = 115*o.a₂^3/28-9*m.pressure := by
  rw [l.low_step]
  norm_num [offset,correction,Finset.sum_range_succ,l.mean₀,l.drift₀,l.a1,l.a₂,l.p4,l.a3,l.a4,
    l.p2,l.p1]
  ring

lemma a6 : v₀.a 6 =
    3*o.z^2*m.pressure/2-o.a₂^3/63-m.pressure/2 := by
  rw [l.a_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.h6,l.low6,l.tiltF6,l.coreF1,l.coreF2,l.a4,l.coreF3,
    l.coreF4,l.a₂,l.a1,l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,l.b1]
  ring

lemma d6 : v₀.d 6 =
    9*o.z^2*m.pressure/2-o.a₂^3/21-3*m.pressure/2 := by
  rw [l.d_step]
  norm_num [l.a6]
  ring

lemma p6 : v₀.p 6 =
    -9*o.z^2*m.pressure/4-341*o.a₂^3/168+3*m.pressure/4 := by
  rw [l.first_cube (by decide)]
  norm_num [correction,Finset.sum_range_succ,l.a6,l.a1,l.a₂,l.p4,l.a3,l.a4,l.p2,l.p1]
  ring

lemma coreF6 : v₀.coreF m 6 =
    9*o.z^2*m.pressure/2+341*o.a₂^3/84-21*m.pressure/2 := by
  rw [l.diagonal (by decide)]
  norm_num [l.a6,l.low6]
  ring

lemma g6 : v₀.g 6 = o.j₆/3-3*m.g := by
  rw [l.g_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.j₆,l.recoilF6,l.outerF6,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.b1,outerF1,outerF2,outerF3,l.c2,l.c1]
  ring

lemma c6 : v₀.c 6 = o.j₆/9-m.g := by
  rw [l.c_step (by decide)]
  norm_num [l.g6]
  ring

lemma sqMean6 : v₀.sqMean m 6 = o.j₆/9+o.a₂*m.mix-m.g := by
  rw [Rows.sqMean]
  norm_num [offset,l.c6,l.a₂]
  ring

lemma sqDiff6 : v₀.sqDiff m 6 = -3*o.z*o.a₂^2/14-o.a₂*m.shift := by
  rw [Rows.sqDiff]
  norm_num [offset,l.a₂,l.b4]
  ring

lemma mean6 : v₀.mean m 6 =
    35*o.z^3*m.shift*m.mix/2+15*o.z^2*o.a₂*m.mix/2-15*o.z*m.shift*m.mix/2
      +5*o.g₃^2/6-o.j₆/6-3*o.a₂*m.mix/2+3*m.g/2 := by
  rw [l.mean_step (by decide)]
  norm_num [Rows.adjustMean,correction,Finset.sum_range_succ,l.sqMean6,l.sqMean1,l.sqMean2,
    l.sqMean3,l.mean3,l.mean2,l.mean1,sqDiff1,l.sqDiff2,l.drift4,l.sqDiff3,
    l.sqDiff4,l.drift2,l.drift1]
  ring

lemma drift6 : v₀.drift m 6 =
    -35*o.z^3*m.shift^2/2-35*o.z^3*m.mix/2-15*o.z^2*o.a₂*m.shift/2
      +9*o.z*o.a₂^2/28+15*o.z*m.shift^2/2+15*o.z*m.mix/2+3*o.a₂*m.shift/2 := by
  rw [l.drift_step (by decide)]
  norm_num [Rows.adjustDiff,correction,Finset.sum_range_succ,l.sqDiff6,l.sqMean1,l.sqMean2,
    l.drift3,l.sqMean4,l.drift2,l.drift1,sqDiff1,l.sqDiff2,l.mean4,l.sqDiff3,
    l.mean2,l.mean1,l.drift4,l.sqDiff4]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
