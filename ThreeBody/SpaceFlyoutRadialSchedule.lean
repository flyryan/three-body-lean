module

public import ThreeBody.SpaceFlyoutRadialExtrema

/-! # The unwrapped phase enumerates every late extremum -/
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
namespace Clock
variable (g : Clock M f)

lemma phase_limit : Tendsto g.phase atTop atTop :=
  (tendsto_atTop_add_const_right atTop g.angle
    (tendsto_id.const_mul_atTop g.rate_pos)).atTop_add (g.correction_decay.limit (by decide))

lemma regular_phase :
    ∀ᶠ t in atTop, HasDerivAt g.phase (g.periodRate+g.slopeError t) t ∧
      0 < g.periodRate+g.slopeError t := by
  have hl := (g.slope_decay.limit (by decide)).eventually
    (lt_mem_nhds (neg_neg_of_pos g.rate_pos))
  filter_upwards [g.correction_derivative,hl] with t ht hu
  refine ⟨?_,by linarith only [hu]⟩
  have he := (((hasDerivAt_id' t).const_mul g.periodRate).add_const g.angle).add ht
  rw [mul_one] at he
  exact he

lemma radial_sign :
    ∀ᶠ t in atTop, ∃ d : ℝ, 0 < d ∧
      HasDerivAt (fun u => lengthAt f u ^ 2 / 2) (d * sin (g.phase t)) t := by
  filter_upwards [g.alignment,eventually_gt_atTop g.T] with t ht hT
  obtain ⟨d,hd,he⟩ := ht
  exact ⟨d,hd,he ▸ g.radius_sq hT⟩

lemma extrema :
    ∀ᶠ t in atTop, (IsLocalMin (lengthAt f) t ↔ cos (g.phase t) = 1) ∧
      (IsLocalMax (lengthAt f) t ↔ cos (g.phase t) = -1) ∧
      (cos (g.phase t) = 1 → Low (lengthAt f) t) ∧
      (cos (g.phase t) = -1 → High (lengthAt f) t) := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp g.radial_sign
  filter_upwards [eventually_gt_atTop u,g.regular_phase] with t ht hp
  apply classify_extrema (fun _ => norm_nonneg _) hp.1 hp.2
  filter_upwards [lt_mem_nhds ht] with s hs
  exact hu s hs.le

lemma station (ht : g.T < t) (h : IsLocalExtr (lengthAt f) t) : g.sine t = 0 := by
  have he : IsLocalExtr (fun s => lengthAt f s ^ 2/2) t := by
    rcases h with hm|hm
    · left
      filter_upwards [hm] with s hs
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hs 2) two_pos.le
    right
    filter_upwards [hm] with s hs
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hs 2) two_pos.le
  have hz := (g.radius_sq ht).deriv.symm.trans he.deriv_eq_zero
  rw [Frequency.sine,hz,mul_zero]

lemma extrema_values : ∀ᶠ t in atTop,
    (IsLocalMin (lengthAt f) t → g.cosine t = ‖g.average t‖) ∧
    (IsLocalMax (lengthAt f) t → g.cosine t = -‖g.average t‖) := by
  filter_upwards [g.local_window,g.extrema,eventually_gt_atTop g.T] with t ht hu hT
  have h := (g.components (lt_of_lt_of_le (by norm_num) ht.1)).2
  constructor
  · intro hm
    rw [hu.1.mp hm,g.station hT (.inl hm),cos_zero,mul_one,mul_one,zero_mul,add_zero] at h
    exact h.symm
  intro hm
  rw [hu.2.1.mp hm,g.station hT (.inr hm),cos_zero,mul_neg_one,mul_one,zero_mul,add_zero] at h
  exact h.symm

end Clock

end RadialPhase
end Tidal

end ThreeBody.Space
