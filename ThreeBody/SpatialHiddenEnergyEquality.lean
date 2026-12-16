module

public import ThreeBody.SpatialHiddenEnergyUniform

/-! # Classifying the critical error from the sign of the first correction -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Measurement
variable {q₁ q₂ : ℝ → ℝ} {ρ : ℝ}

/-- When the signed difference approaches its coefficient from below,
a positive leading term admits ambiguity at equality. A negative one
gives disjoint readings there. -/
theorem critical_case (he : q₁ t=q₂ t) (hρ : 0 ≤ ρ)
    (lim : Tendsto (fun s => (q₁ s-q₂ s)/|s-t|^ρ) (𝓝[≠] t) (𝓝 c))
    (hu : ∀ᶠ s in 𝓝[≠] t, (q₁ s-q₂ s)/|s-t|^ρ < c) :
    (0<c → Tie q₁ q₂ t (|c|/2) ρ) ∧ (c<0 → Clear q₁ q₂ t (|c|/2) ρ) := by
  have norm (s : ℝ) : |q₁ s-q₂ s|/|s-t|^ρ = |(q₁ s-q₂ s)/|s-t|^ρ| := by
    rw [abs_div,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) ρ)]
  constructor
  · intro hc
    apply near he hρ (by positivity)
    filter_upwards [hu,lim.eventually_const_lt hc] with s hs hw
    rw [norm,abs_of_pos hw,abs_of_pos hc,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hs.le
  intro hc
  apply far
  filter_upwards [hu] with s hs
  rw [norm,abs_of_neg (hs.trans hc),abs_of_neg hc,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact neg_lt_neg hs

end Measurement

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
