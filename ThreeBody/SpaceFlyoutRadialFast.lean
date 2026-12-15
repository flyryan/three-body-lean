module

public import ThreeBody.SpaceFlyoutRadialVector

/-! # Near an impact the radial pairing dominates the time increment -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace RadialPhase
open BoundedPair (Tail Outcome lengthAt clearance)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
/-- A lower derivative bound on both sides, with a continuous value at t. -/
lemma steep_near {P : ℝ → ℝ} (hp : ContinuousAt P t) (hz : P t = 0)
    (hd : ∀ᶠ s in 𝓝[≠] t, ∃ d : ℝ, HasDerivAt P d s ∧ 1 ≤ d) :
    ∀ᶠ s in 𝓝[≠] t, |s-t| ≤ |P s| := by
  obtain ⟨ε,hε,hq⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hd)
  have hc (u : ℝ) (hu : dist u t < ε) : ContinuousAt P u := by
    rcases eq_or_ne u t with h|h
    · exact h ▸ hp
    obtain ⟨_,hx,_⟩ := hq hu h
    exact hx.continuousAt
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε),
    self_mem_nhdsWithin] with s hs hne
  have hneq : s ≠ t := hne
  rw [Metric.mem_ball,Real.dist_eq] at hs
  rcases hneq.lt_or_gt with hst|hts
  · have hh (u : ℝ) (hu : u ∈ Icc s t) : dist u t < ε := by
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith only [hu.1,hu.2,(abs_lt.mp hs).1,hε]
    obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope P hst
      (fun u hu => (hc u (hh u hu)).continuousWithinAt)
      (fun u hu => (hq (hh u (Ioo_subset_Icc_self hu)) hu.2.ne).choose_spec.1.differentiableAt.differentiableWithinAt)
    obtain ⟨d,hx,hi⟩ := hq (hh u (Ioo_subset_Icc_self hu)) hu.2.ne
    rw [hx.deriv,hz] at he
    have h := (le_div_iff₀ (sub_pos.mpr hst)).mp (hi.trans_eq he)
    rw [abs_of_neg (sub_neg.mpr hst)]
    linarith only [h,neg_le_abs (P s)]
  have hh (u : ℝ) (hu : u ∈ Icc t s) : dist u t < ε := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hu.1,hu.2,(abs_lt.mp hs).2,hε]
  obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope P hts
    (fun u hu => (hc u (hh u hu)).continuousWithinAt)
    (fun u hu => (hq (hh u (Ioo_subset_Icc_self hu)) hu.1.ne').choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨d,hx,hi⟩ := hq (hh u (Ioo_subset_Icc_self hu)) hu.1.ne'
  rw [hx.deriv,hz] at he
  have h := (le_div_iff₀ (sub_pos.mpr hts)).mp (hi.trans_eq he)
  rw [abs_of_pos (sub_pos.mpr hts)]
  linarith only [h,le_abs_self (P s)]

lemma Leg.fast (g : Leg M f) (ht : g.T < t) (hz : lengthAt f t = 0) :
    ∀ᶠ s in 𝓝[≠] t, |s-t| ≤ |pairing f s| := by
  apply steep_near (g.pairing_cont ht) (pairing_zero hz)
  have h := g.physical ht.le
  have hi : ContinuousAt (Detection.effect M f) t :=
    (pair_cont.continuousAt.comp h.cont).inner
      (BoundedPair.field_continuous h (g.separation_pos ht.le))
  have hc : ContinuousAt (fun s =>
      (1-2*instant M g.e f s - Detection.effect M f s)*lengthAt f s) t :=
    ((continuousAt_const.sub (continuousAt_const.mul (g.instant_cont ht.le))).sub hi).mul
      (g.length_cont ht.le)
  have hk : (1-2*instant M g.e f t - Detection.effect M f t)*lengthAt f t < gm M := by
    rw [hz,mul_zero]
    exact gm_pos M
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht),h.isolated,
    mem_nhdsWithin_of_mem_nhds (hc.eventually (gt_mem_nhds hk))] with s hs ho hu
  have hr : 0 < lengthAt f s := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  refine ⟨_,g.pairing_rate hs.le ho,?_⟩
  linarith only [(lt_div_iff₀ hr).mpr hu]

end RadialPhase
end Tidal

end ThreeBody.Space
