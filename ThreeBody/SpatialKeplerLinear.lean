module

public import ThreeBody.SpatialKeplerAsymptote

/-! # The outer velocity alone forces linear separation -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

lemma growth {F G : ℝ → ℝ} (ha : 0 < a)
    (h : ∀ᶠ t in atTop, HasDerivAt F (G t) t ∧ a ≤ G t) :
    ∀ᶠ t in atTop, a/2*t ≤ F t := by
  obtain ⟨T,h⟩ := eventually_atTop.mp h
  have he : Tendsto (fun t : ℝ => a/2*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  filter_upwards [eventually_gt_atTop T,he.eventually
    (eventually_ge_atTop (a*T-F T))] with t ht ht'
  obtain ⟨s,hs,hh⟩ := exists_hasDerivAt_eq_slope F G ht
    (fun t ht => (h t ht.1).1.continuousAt.continuousWithinAt)
    (fun t ht => (h t ht.1.le).1)
  have hb := (le_div_iff₀ (sub_pos.mpr ht)).mp ((h s hs.1.le).2.trans hh.le)
  linarith only [ht',hb]

/-- A nonzero limit of the outer velocity forces at least linear
recession. The projection in the limiting direction suffices. -/
lemma linear_escape (hu : 0 < ‖U‖)
    (h : Tendsto (fun t => Flyout.offset M (deriv f t)) atTop (𝓝 U)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atTop, c*t ≤ Detection.rho M f t := by
  let F := fun t => ⟪Flyout.offset M (f t),U⟫
  let G := fun t => ⟪Flyout.offset M (deriv f t),U⟫
  have hh : Tendsto G atTop (𝓝 (‖U‖^2)) := by
    rw [←real_inner_self_eq_norm_sq]
    exact h.inner tendsto_const_nhds
  have hp : 0 < ‖U‖^2/2 := by positivity
  have hd : ∀ᶠ t in atTop, HasDerivAt F (G t) t ∧ ‖U‖^2/2 ≤ G t := by
    filter_upwards [hh.eventually (lt_mem_nhds (show ‖U‖^2/2 < ‖U‖^2 by
      linarith only [hp]))] with t ht
    have hc : DifferentiableAt ℝ f t := by
      by_contra hn
      have hz : G t = 0 := by simp [G,deriv_zero_of_not_differentiableAt hn,Flyout.offset,pair]
      exact (hp.trans ht).ne' hz
    refine ⟨?_,ht.le⟩
    simpa only [inner_zero_right,zero_add] using (Flyout.offset_deriv M
      hc.hasDerivAt).inner ℝ (hasDerivAt_const t U)
  refine ⟨‖U‖/4,by positivity,?_⟩
  filter_upwards [growth hp hd] with t ht
  apply le_of_mul_le_mul_right _ hu
  rw [show ‖U‖/4*t*‖U‖ = ‖U‖^2/2/2*t by ring]
  exact ht.trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))

end Tidal.Scattering

end ThreeBody.Space
