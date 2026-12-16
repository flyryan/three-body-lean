module

public import ThreeBody.SpaceFlyoutCoulombImpactRowTwo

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
lemma tiltF4 : v₀.tiltF m 4 = 0 := by
  rw [l.tilt_step]
  norm_num [offset,l.drift₀]

lemma recoilF4 : v₀.recoilF m 4 = 0 := by
  rw [l.recoil_step]
  norm_num [offset]

omit l in
lemma outerF4 : v₀.outerF m 4 = 0 := by
  rw [outer_step]
  norm_num [offset]

lemma h4 : v₀.h 4 = o.a₂^2 := by
  rw [l.h_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.coreF2,l.d2,l.d1,l.tiltF1,l.tiltF2,l.e1]
  ring

lemma i4 : v₀.i 4 = 0 := by
  rw [l.i_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.f2,l.f1,l.tiltF1,l.tiltF2,l.g1,l.recoilF1,
    l.recoilF2,l.d1,outerF1,outerF2,l.e1]

lemma j4 : v₀.j 4 = 0 := by
  rw [l.j_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.recoilF1,l.recoilF2,l.f1,outerF1,outerF2,l.g1]

lemma low4 : v₀.low m 4 = -15*o.a₂^2/4 := by
  rw [l.low_step]
  norm_num [offset,correction,Finset.sum_range_succ,l.a1,l.a₂,l.p2,l.p1]
  ring

lemma a4 : v₀.a 4 = o.a₂^2/28 := by
  rw [l.a_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.h4,l.low4,l.tiltF4,l.coreF1,l.coreF2,l.a₂,l.a1,l.tiltF1,
    l.tiltF2,l.b1]
  ring

lemma d4 : v₀.d 4 = o.a₂^2/14 := by
  rw [l.d_step]
  norm_num [l.a4]
  ring

lemma p4 : v₀.p 4 = 51*o.a₂^2/28 := by
  rw [l.first_cube (by decide)]
  norm_num [correction,Finset.sum_range_succ,l.a4,l.a1,l.a₂,l.p2,l.p1]
  ring

lemma coreF4 : v₀.coreF m 4 = -51*o.a₂^2/14 := by
  rw [l.diagonal (by decide)]
  norm_num [l.a4,l.low4]
  ring

lemma e4 : v₀.e 4 = -3*o.z*o.a₂^2/7 := by
  rw [l.e_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.i4,l.coreF4,l.tiltF4,l.coreF1,l.coreF2,l.b2,l.b1,
    l.tiltF1,l.tiltF2,l.c1]
  ring

lemma f4 : v₀.f 4 = 0 := by
  rw [l.f_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.i4,l.recoilF4,outerF4,l.recoilF1,l.recoilF2,l.a1,
    outerF1,outerF2,l.b1]

lemma g4 : v₀.g 4 = 0 := by
  rw [l.g_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.j4,l.recoilF4,outerF4,l.recoilF1,l.recoilF2,l.b1,
    outerF1,outerF2,l.c1]

lemma b4 : v₀.b 4 = -3*o.z*o.a₂^2/28 := by
  rw [l.b_step (by decide)]
  norm_num [l.e4,l.f4]
  ring

lemma c4 : v₀.c 4 = 0 := by
  rw [l.c_step (by decide)]
  norm_num [l.g4]

lemma sqMean4 : v₀.sqMean m 4 = m.mix := by
  rw [Rows.sqMean]
  norm_num [offset,l.c4,l.a₀]

lemma sqDiff4 : v₀.sqDiff m 4 = o.z*o.a₂-m.shift := by
  rw [Rows.sqDiff]
  norm_num [offset,l.a₀,l.b2]
  ring

lemma mean4 : v₀.mean m 4 = 15*o.z^2*m.mix/2-3*m.mix/2 := by
  rw [l.mean_step (by decide)]
  norm_num [Rows.adjustMean,correction,Finset.sum_range_succ,l.sqMean4,l.sqMean1,l.mean2,
    l.mean1,sqDiff1,l.sqDiff2,l.drift2,l.drift1]
  ring

lemma drift4 : v₀.drift m 4 =
    -15*o.z^2*m.shift/2-3*o.z*o.a₂/2+3*m.shift/2 := by
  rw [l.drift_step (by decide)]
  norm_num [Rows.adjustDiff,correction,Finset.sum_range_succ,l.sqDiff4,l.sqMean1,l.sqMean2,
    l.drift1,sqDiff1,l.mean2,l.mean1,l.sqDiff2,l.drift2]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
