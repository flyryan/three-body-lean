module

public import ThreeBody.SpatialWindowSharpStarts

/-! # Bounding the gaps by their tangent lines -/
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
namespace Sharp

variable {p v : ℝ → ℝ}

lemma on_window {R : ℝ → Prop} (h : ∀ᶠ s in 𝓝 (0:ℝ), R s) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (-δ) δ, R s := by
  obtain ⟨r,hr,hw⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
  intro s hs
  apply hw
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt (abs_le.mpr hs) hδ.2

lemma dates (s δ : ℝ) : s∈Dates 0 δ ↔ s∈Icc (-δ) δ := by
  simp only [Dates,mem_ofPred_eq,sub_zero,abs_le,mem_Icc]

theorem Curve.tangent (h : Curve p v a b c) (hc : 0<c) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (-δ) δ, s≠0 → a+b*s < p s := by
  have hw : ∀ᶠ u in 𝓝[≠] (0:ℝ), 0 < (v u-b)/u := by
    have h₁ := h.acceleration.tendsto_slope_zero.eventually (lt_mem_nhds hc)
    simpa only [zero_add,h.slope,smul_eq_mul,div_eq_inv_mul] using h₁
  rw [eventually_nhdsWithin_iff] at hw
  filter_upwards [on_window (h.near.and hw)] with δ hδ
  rintro s hs hn
  have hd : (0:ℝ) ∈ Icc (-δ) δ := ⟨by linarith [hs.1,hs.2],by linarith [hs.1,hs.2]⟩
  have between {x y : ℝ} (hx : x∈Icc (-δ) δ) (hy : y∈Icc (-δ) δ) (hxy : x<y) :
      ∃ u∈Ioo x y, v u=(p y-p x)/(y-x) := by
    have hh : Icc x y ⊆ Icc (-δ) δ := Icc_subset_Icc hx.1 hy.2
    exact exists_hasDerivAt_eq_slope p v hxy
      (fun u hu => (hδ _ (hh hu)).1.continuousAt.continuousWithinAt)
      (fun u hu => (hδ _ (hh (Ioo_subset_Icc_self hu))).1)
  rcases lt_or_gt_of_ne hn with hn|hn
  · obtain ⟨u,hu,he⟩ := between hs hd hn
    have hv := (hδ u ⟨hs.1.trans hu.1.le,hu.2.le.trans hd.2⟩).2 hu.2.ne
    have hv' := (lt_div_iff_of_neg hu.2).mp hv
    rw [h.start,eq_div_iff (sub_ne_zero.mpr hn.ne')] at he
    nlinarith only [he,mul_pos_of_neg_of_neg (show v u-b<0 by linarith) hn]
  obtain ⟨u,hu,he⟩ := between hd hs hn
  have hv := (hδ u ⟨hd.1.trans hu.1.le,hu.2.le.trans hs.2⟩).2 hu.1.ne'
  have hv' := (lt_div_iff₀ hu.1).mp hv
  rw [h.start,eq_div_iff (sub_ne_zero.mpr hn.ne')] at he
  nlinarith only [he,mul_pos (show 0<v u-b by linarith) hn]

theorem Curve.increases (h : Curve p v a b c) (hb : 0<b) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), StrictMonoOn p (Icc (-δ) δ) := by
  have hw : ∀ᶠ u in 𝓝 (0:ℝ), 0 < v u :=
    h.acceleration.continuousAt.eventually (lt_mem_nhds (h.slope.symm ▸ hb))
  filter_upwards [on_window (h.near.and hw)] with δ hδ
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun u hu => (hδ u hu).1.continuousAt.continuousWithinAt)
  intro u hu
  obtain ⟨ha,hb⟩ := hδ u (interior_subset hu)
  rw [ha.deriv]
  exact hb

end Sharp
end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
