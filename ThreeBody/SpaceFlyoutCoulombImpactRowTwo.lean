module

public import ThreeBody.SpaceFlyoutCoulombImpactRowOne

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
lemma tiltF2 : v₀.tiltF m 2 = 0 := by
  rw [l.tilt_step]
  norm_num [offset]

lemma recoilF2 : v₀.recoilF m 2 = 0 := by
  rw [l.recoil_step]
  norm_num [offset]

omit l in
lemma outerF2 : v₀.outerF m 2 = 0 := by
  rw [outer_step]
  norm_num [offset]

lemma j2 : v₀.j 2 = 0 := by
  rw [l.j_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.recoilF1,outerF1]

lemma low2 : v₀.low m 2 = 0 := by
  rw [l.low_step]
  norm_num [offset,correction,Finset.sum_range_succ,l.a1]

lemma d2 : v₀.d 2 = o.a₂ := by
  rw [l.d_step]
  norm_num [l.a₂]

lemma p2 : v₀.p 2 = -3*o.a₂/2 := by
  rw [l.first_cube (by decide)]
  norm_num [correction,Finset.sum_range_succ,l.a₂,l.a1]
  ring

lemma coreF2 : v₀.coreF m 2 = 3*o.a₂ := by
  rw [l.diagonal (by decide)]
  norm_num [l.a₂,l.low2]

lemma e2 : v₀.e 2 = o.z*o.a₂ := by
  rw [l.e_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.i₂,l.coreF2,l.tiltF2,l.coreF1,l.tiltF1]
  ring

lemma f2 : v₀.f 2 = 0 := by
  rw [l.f_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.i₂,l.recoilF2,outerF2,l.recoilF1,outerF1]

lemma g2 : v₀.g 2 = 0 := by
  rw [l.g_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.j2,l.recoilF2,outerF2,l.recoilF1,outerF1]

lemma b2 : v₀.b 2 = o.z*o.a₂/2 := by
  rw [l.b_step (by decide)]
  norm_num [l.e2,l.f2]

lemma c2 : v₀.c 2 = 0 := by
  rw [l.c_step (by decide)]
  norm_num [l.g2]

lemma sqMean2 : v₀.sqMean m 2 = 0 := by
  rw [Rows.sqMean]
  norm_num [offset,l.c2]

lemma sqDiff2 : v₀.sqDiff m 2 = 2*o.z := by
  rw [Rows.sqDiff]
  norm_num [offset,l.b₀]

lemma mean2 : v₀.mean m 2 = 0 := by
  rw [l.mean_step (by decide)]
  norm_num [Rows.adjustMean,correction,Finset.sum_range_succ,l.sqMean2,l.mean1,sqDiff1]

lemma drift2 : v₀.drift m 2 = -3*o.z := by
  rw [l.drift_step (by decide)]
  norm_num [Rows.adjustDiff,correction,Finset.sum_range_succ,l.sqDiff2,l.sqMean1,l.mean1,
    sqDiff1]
  ring

lemma tiltF3 : v₀.tiltF m 3 = 0 := by
  rw [l.tilt_step]
  norm_num [offset]

lemma recoilF3 : v₀.recoilF m 3 = 0 := by
  rw [l.recoil_step]
  norm_num [offset]

omit l in
lemma outerF3 : v₀.outerF m 3 = 0 := by
  rw [outer_step]
  norm_num [offset]

lemma h3 : v₀.h 3 = 0 := by
  rw [l.h_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.d1,l.tiltF1,l.e1]

lemma i3 : v₀.i 3 = 0 := by
  rw [l.i_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.f1,l.tiltF1,l.g1,l.recoilF1,l.d1,outerF1,l.e1]

lemma low3 : v₀.low m 3 = 0 := by
  rw [l.low_step]
  norm_num [offset,correction,Finset.sum_range_succ,l.a1,l.p1]

lemma a3 : v₀.a 3 = 0 := by
  rw [l.a_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.h3,l.low3,l.tiltF3,l.coreF1,l.a1,l.tiltF1,l.b1]

lemma d3 : v₀.d 3 = 0 := by
  rw [l.d_step]
  norm_num [l.a3]

lemma p3 : v₀.p 3 = 0 := by
  rw [l.first_cube (by decide)]
  norm_num [correction,Finset.sum_range_succ,l.a3,l.a1,l.p1]

lemma coreF3 : v₀.coreF m 3 = 0 := by
  rw [l.diagonal (by decide)]
  norm_num [l.a3,l.low3]

lemma e3 : v₀.e 3 = 0 := by
  rw [l.e_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.i3,l.coreF3,l.tiltF3,l.coreF1,l.b1,l.tiltF1,l.c1]

lemma b3 : v₀.b 3 = o.f₃/3 := by
  rw [l.b_step (by decide)]
  norm_num [l.e3,l.f₃]

lemma c3 : v₀.c 3 = 2*o.g₃/3 := by
  rw [l.c_step (by decide)]
  norm_num [l.g₃]

lemma sqMean3 : v₀.sqMean m 3 = 2*o.g₃/3 := by
  rw [Rows.sqMean]
  norm_num [offset,l.c3]

lemma sqDiff3 : v₀.sqDiff m 3 = 0 := by
  rw [Rows.sqDiff]
  norm_num [offset,l.b1]

lemma mean3 : v₀.mean m 3 = -o.g₃ := by
  rw [l.mean_step (by decide)]
  norm_num [Rows.adjustMean,correction,Finset.sum_range_succ,l.sqMean3,l.sqMean1,l.mean1,
    sqDiff1,l.drift1]

lemma drift3 : v₀.drift m 3 = 0 := by
  rw [l.drift_step (by decide)]
  norm_num [Rows.adjustDiff,correction,Finset.sum_range_succ,l.sqDiff3,l.sqMean1,l.drift1,
    sqDiff1,l.mean1]

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
