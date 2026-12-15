module

public import ThreeBody.SpaceFlyoutRadialAnomaly

/-! # A local test that does not divide by the inner distance -/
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
/-- At a simple zero of P, a function with derivative equal to any
positive multiple of P has a strict local extremum. The multiplier
need not be bounded or continuous. -/
lemma turn_test {F P : ℝ → ℝ} (h : HasDerivAt P d t) (hp : P t = 0) (hd : d ≠ 0)
    (he : ∀ᶠ s in 𝓝 t, ∃ k : ℝ, 0 < k ∧ HasDerivAt F (k*P s) s) :
    ∀ᶠ s in 𝓝[≠] t, 0 < d*(F s - F t) := by
  have hr : ∀ᶠ s in 𝓝[≠] t, 0 < (d*P s)/(s-t) := by
    have ht := (h.tendsto_slope.const_mul d).eventually (lt_mem_nhds
      (mul_self_pos.mpr hd))
    filter_upwards [ht] with s hs
    rw [slope_def_field,hp,sub_zero,←mul_div_assoc] at hs
    exact hs
  obtain ⟨ε,hε,hq⟩ := Metric.eventually_nhds_iff.mp
    (he.and (eventually_nhdsWithin_iff.mp hr))
  let G : ℝ → ℝ := fun u => d*F u
  have derivs (u : ℝ) (hu : dist u t < ε) :
      DifferentiableAt ℝ G u ∧ (u ≠ t → 0 < deriv G u / (u-t)) := by
    obtain ⟨⟨k,hk,hh⟩,hy⟩ := hq hu
    have hx : HasDerivAt G (d*(k*P u)) u := hh.const_mul _
    refine ⟨hx.differentiableAt,fun hn => ?_⟩
    rw [hx.deriv,mul_left_comm,mul_div_assoc]
    exact mul_pos hk (hy hn)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε),
    self_mem_nhdsWithin] with s hs hne
  have hneq : s ≠ t := hne
  rw [Metric.mem_ball,Real.dist_eq] at hs
  rw [mul_sub]
  rcases hneq.lt_or_gt with hst|hts
  · have hq (u : ℝ) (hu : u ∈ Icc s t) : dist u t < ε := by
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith only [hu.1,hu.2,(abs_lt.mp hs).1,hε]
    obtain ⟨u,hu,heq⟩ := exists_deriv_eq_slope G hst
      (fun u hu => (derivs u (hq u hu)).1.continuousAt.continuousWithinAt)
      (fun u hu => (derivs u (hq u (Ioo_subset_Icc_self hu))).1.differentiableWithinAt)
    have ht := (derivs u (hq u (Ioo_subset_Icc_self hu))).2 hu.2.ne
    rw [heq,div_pos_iff] at ht
    have hi := (div_lt_iff₀ (sub_pos.mpr hst)).mp
      ((ht.resolve_left (fun he => (sub_neg.mpr hu.2).not_ge he.2.le)).1)
    rw [zero_mul] at hi
    exact sub_pos.mpr (sub_neg.mp hi)
  have hq (u : ℝ) (hu : u ∈ Icc t s) : dist u t < ε := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hu.1,hu.2,(abs_lt.mp hs).2,hε]
  obtain ⟨u,hu,heq⟩ := exists_deriv_eq_slope G hts
    (fun u hu => (derivs u (hq u hu)).1.continuousAt.continuousWithinAt)
    (fun u hu => (derivs u (hq u (Ioo_subset_Icc_self hu))).1.differentiableWithinAt)
  have ht := (derivs u (hq u (Ioo_subset_Icc_self hu))).2 hu.1.ne'
  rw [heq,div_pos_iff_of_pos_right (sub_pos.mpr hu.1),
    div_pos_iff_of_pos_right (sub_pos.mpr hts)] at ht
  exact ht

end RadialPhase
end Tidal

end ThreeBody.Space
