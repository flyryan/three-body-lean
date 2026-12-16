module

public import ThreeBody.SpaceFlyoutCoulombImpactSeriesModes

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
lemma tiltF1 : v₀.tiltF m 1 = 0 := by
  rw [l.tilt_step]
  norm_num [offset]

lemma recoilF1 : v₀.recoilF m 1 = 0 := by
  rw [l.recoil_step]
  norm_num [offset]

omit l in
lemma outerF1 : v₀.outerF m 1 = 0 := by
  rw [outer_step]
  norm_num [offset]

lemma h1 : v₀.h 1 = 0 := by
  rw [l.h_step (by decide)]
  norm_num [mid,Finset.sum_range_succ]

lemma i1 : v₀.i 1 = 0 := by
  rw [l.i_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ]

lemma j1 : v₀.j 1 = 0 := by
  rw [l.j_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ]

lemma low1 : v₀.low m 1 = 0 := by
  rw [l.low_step]
  norm_num [offset,correction,Finset.sum_range_succ]

lemma a1 : v₀.a 1 = 0 := by
  rw [l.a_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.h1,l.low1,l.tiltF1]

lemma d1 : v₀.d 1 = 0 := by
  rw [l.d_step]
  norm_num [l.a1]

lemma p1 : v₀.p 1 = 0 := by
  rw [l.first_cube (by decide)]
  norm_num [correction,Finset.sum_range_succ,l.a1]

lemma coreF1 : v₀.coreF m 1 = 0 := by
  rw [l.diagonal (by decide)]
  norm_num [l.a1,l.low1]

lemma e1 : v₀.e 1 = 0 := by
  rw [l.e_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.i1,l.coreF1,l.tiltF1]

lemma f1 : v₀.f 1 = 0 := by
  rw [l.f_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.i1,l.recoilF1,outerF1]

lemma g1 : v₀.g 1 = 0 := by
  rw [l.g_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.j1,l.recoilF1,outerF1]

lemma b1 : v₀.b 1 = 0 := by
  rw [l.b_step (by decide)]
  norm_num [l.e1,l.f1]

lemma c1 : v₀.c 1 = 0 := by
  rw [l.c_step (by decide)]
  norm_num [l.g1]

lemma sqMean1 : v₀.sqMean m 1 = 0 := by
  rw [Rows.sqMean]
  norm_num [offset,l.c1]

omit l in
lemma sqDiff1 : v₀.sqDiff m 1 = 0 := by
  rw [Rows.sqDiff]
  norm_num [offset]

lemma mean1 : v₀.mean m 1 = 0 := by
  rw [l.mean_step (by decide)]
  norm_num [Rows.adjustMean,correction,Finset.sum_range_succ,l.sqMean1]

lemma drift1 : v₀.drift m 1 = 0 := by
  rw [l.drift_step (by decide)]
  norm_num [Rows.adjustDiff,correction,Finset.sum_range_succ,sqDiff1]

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
