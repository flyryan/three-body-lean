module

public import ThreeBody.SpaceFlyoutCoulombImpactRowThirteen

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
lemma i5 : v₀.i 5 = o.f₃*o.a₂ := by
  rw [l.i_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.coreF2,l.f₃,l.f2,l.f1,l.tiltF1,l.tiltF2,l.g2,
    l.g1,l.recoilF1,l.recoilF2,l.recoilF3,l.d1,outerF1,outerF2,outerF3,l.e1]
  ring

lemma e5 : v₀.e 5 = o.f₃*o.a₂/3 := by
  rw [l.e_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.i5,l.coreF5,l.tiltF5,l.coreF1,l.coreF2,l.b3,l.coreF3,
    l.b1,l.tiltF1,l.tiltF2,l.c2,l.c1]
  ring

lemma f5 : v₀.f 5 = o.f₃*o.a₂/2 := by
  rw [l.f_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.i5,l.recoilF5,outerF5,l.recoilF1,l.recoilF2,l.recoilF3,
    l.a1,outerF1,outerF2,outerF3,l.b1]

lemma b5 : v₀.b 5 = o.f₃*o.a₂/6 := by
  rw [l.b_step (by decide)]
  norm_num [l.e5,l.f5]
  ring

lemma i7 : v₀.i 7 = -3*o.f₃*o.a₂^2/7 := by
  rw [l.i_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.coreF2,l.f5,l.coreF3,l.coreF4,l.f₃,l.f2,l.f1,
    l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,l.g2,l.g1,l.recoilF1,l.recoilF2,l.recoilF3,
    l.d3,l.recoilF5,l.d1,outerF1,outerF2,outerF3,l.e3,outerF5,l.e1]
  ring

lemma e7 : v₀.e 7 = -o.f₃*o.a₂^2/7 := by
  rw [l.e_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.i7,l.coreF7,l.tiltF7,l.coreF1,l.coreF2,l.b5,l.coreF3,
    l.coreF4,l.b3,l.coreF5,l.b1,l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,l.c2,l.c1]
  ring

lemma f7 : v₀.f 7 = -3*o.f₃*o.a₂^2/28 := by
  rw [l.f_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.i7,l.recoilF7,l.outerF7,l.recoilF1,l.recoilF2,
    l.recoilF3,l.a3,l.recoilF5,l.a1,outerF1,outerF2,outerF3,outerF4,outerF5,l.b1]
  ring

lemma b7 : v₀.b 7 = -o.f₃*o.a₂^2/28 := by
  rw [l.b_step (by decide)]
  norm_num [l.e7,l.f7]
  ring

lemma sqDiff7 : v₀.sqDiff m 7 = o.f₃*o.a₂/3 := by
  rw [Rows.sqDiff]
  norm_num [offset,l.a3,l.b5]
  ring

lemma drift7 : v₀.drift m 7 =
    35*o.z^2*o.g₃*m.shift/2-5*o.z*o.f₃*m.shift+5*o.z*o.g₃*o.a₂/2-o.f₃*o.a₂/2
      -5*o.g₃*m.shift/2 := by
  rw [l.drift_step (by decide)]
  norm_num [Rows.adjustDiff,correction,Finset.sum_range_succ,l.sqDiff7,l.sqMean1,l.sqMean2,
    l.sqMean3,l.drift4,l.drift3,l.sqMean5,l.drift1,sqDiff1,l.mean5,l.sqDiff3,
    l.sqDiff4,l.mean3,l.mean2,l.mean1,l.sqDiff2,l.drift5,l.sqDiff5,l.drift2]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
