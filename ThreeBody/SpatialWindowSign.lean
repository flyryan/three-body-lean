module

public import ThreeBody.SpatialHiddenEnergyUniform

/-! # Fixed sign and monotonicity to one side of an analytic point -/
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

variable {p₁ p₂ : ℝ → ℝ}

lemma right_sign (h : AnalyticAt ℝ p₁ 0) :
    (∀ᶠ u in 𝓝[>] (0:ℝ), 0 ≤ p₁ u) ∨ (∀ᶠ u in 𝓝[>] (0:ℝ), p₁ u ≤ 0) := by
  by_cases he : ∀ᶠ u in 𝓝 (0:ℝ), p₁ u=0
  · exact Or.inl ((he.filter_mono nhdsWithin_le_nhds).mono (fun _ hh => hh.ge))
  obtain ⟨n,g,hg,h₀,hw⟩ := h.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr he
  have hw' : ∀ᶠ u in 𝓝 (0:ℝ), p₁ u=(u-0)^n*g u := hw
  rcases lt_or_gt_of_ne h₀ with hn|hn
  · right
    have hh : ∀ᶠ u in 𝓝 (0:ℝ), g u<0 := hg.continuousAt.eventually (gt_mem_nhds hn)
    filter_upwards [(hw'.and hh).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with u hu hx
    have hp : 0<u := hx
    rw [hu.1,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hu.2.le
  left
  have hh : ∀ᶠ u in 𝓝 (0:ℝ), 0<g u := hg.continuousAt.eventually (lt_mem_nhds hn)
  filter_upwards [(hw'.and hh).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with u hu hx
  have hp : 0<u := hx
  rw [hu.1,sub_zero]
  exact mul_nonneg (by positivity) hu.2.le

theorem one_side (h : AnalyticAt ℝ p₁ 0) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), MonotoneOn p₁ (Icc 0 d) ∨ AntitoneOn p₁ (Icc 0 d) := by
  obtain ⟨d,hd,hu⟩ := Metric.eventually_nhds_iff.mp h.eventually_analyticAt
  have ha (e : ℝ) (he : e<d) : DifferentiableOn ℝ p₁ (Icc 0 e) := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    apply AnalyticAt.differentiableAt
    apply hu
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
    exact hx.2.trans_lt he
  rcases right_sign h.deriv with hs|hs
  · obtain ⟨k,hk,hk'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
    filter_upwards [Ioo_mem_nhdsGT hd,Ioo_mem_nhdsGT (show 0<k from hk)] with e he hk₁
    have he' := ha e he.2
    left
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) he'.continuousOn (he'.mono interior_subset) ?_
    rw [interior_Icc]
    exact fun _ hx => hk' ⟨hx.1,hx.2.trans hk₁.2⟩
  obtain ⟨k,hk,hk'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  filter_upwards [Ioo_mem_nhdsGT hd,Ioo_mem_nhdsGT (show 0<k from hk)] with e he hk₁
  have he' := ha e he.2
  right
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) he'.continuousOn (he'.mono interior_subset) ?_
  rw [interior_Icc]
  exact fun _ hx => hk' ⟨hx.1,hx.2.trans hk₁.2⟩

end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
