module

public import ThreeBody.SpaceFlyoutRadialDepth

/-! # Late minima and maxima follow a single calendar in physical time -/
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

/-- At the large end the singular loss of precision disappears. -/
lemma height : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
    IsLocalMax (lengthAt f) t → |lengthAt f t - 2*g.axis| * t^3 ≤ C := by
  obtain ⟨K,hK,h⟩ := g.norm_tracking g.zero
  have hp := g.axis_pos
  refine ⟨g.axis*K+1,by positivity,?_⟩
  filter_upwards [h,g.extrema_values,eventually_gt_atTop (0:ℝ)] with t ht hn ht'
  intro hm
  have hv : |‖g.average t‖-1| ≤ |‖g.average t‖^2-1| := by
    rw [show ‖g.average t‖^2-1 = (‖g.average t‖-1)*(‖g.average t‖+1) by ring,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖g.average t‖+1)]
    exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_left (norm_nonneg _))
  have hi := (le_div_iff₀ (pow_pos ht' 3)).mp (hv.trans ht)
  rw [g.radius_formula t,hn.2 hm,
    show g.axis*(1- -‖g.average t‖)-2*g.axis = g.axis*(‖g.average t‖-1) by ring,
    abs_mul,abs_of_pos hp,mul_assoc]
  linarith only [mul_le_mul_of_nonneg_left hi hp.le]

lemma punctual : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
    |t-(g.phase t-g.angle)/g.periodRate| * t^2 ≤ C := by
  obtain ⟨K,hK,h⟩ := g.correction_decay
  have hp := g.rate_pos
  refine ⟨K/g.periodRate+1,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t ht hT
  have hv : t-(g.phase t-g.angle)/g.periodRate = -(g.correction t/g.periodRate) := by
    rw [phase]
    field_simp
    ring
  rw [hv,abs_neg,abs_div,abs_of_pos hp,div_mul_eq_mul_div]
  have hi := div_le_div_of_nonneg_right ((le_div_iff₀ (sq_pos_of_pos hT)).mp ht) hp.le
  rw [Real.norm_eq_abs] at hi
  linarith only [hi]

end Clock

/-- A single phase labels all the minima and maxima, with calendar-time
estimates for their arrival and distance. No other local extrema occur. -/
structure Schedule (f : ℝ → Triple3) (a n θ : ℝ) (p : ℝ → ℝ) (T C : ℝ) : Prop where
  start : 0 < T
  constant : 0 < C
  continuous : ContinuousOn p (Ici T)
  increasing : StrictMonoOn p (Ici T)
  reaches : Tendsto p atTop atTop
  timing : ∀ t ≥ T, |t-(p t-θ)/n| * t^2 ≤ C
  minima : ∀ t ≥ T, IsLocalMin (lengthAt f) t ↔ ∃ k : ℤ, (k:ℝ)*(2*π) = p t
  maxima : ∀ t ≥ T, IsLocalMax (lengthAt f) t ↔ ∃ k : ℤ, π+(k:ℝ)*(2*π) = p t
  lower : ∀ t ≥ T, IsLocalMin (lengthAt f) t →
    Low (lengthAt f) t ∧ lengthAt f t*t^4 ≤ C ∧ (pair (f t) = 0 ↔ BoundedPair.turn f t = 0)
  upper : ∀ t ≥ T, IsLocalMax (lengthAt f) t →
    High (lengthAt f) t ∧ |lengthAt f t-2*a| * t^3 ≤ C

theorem Clock.schedule (g : Clock M f) :
    ∃ T C : ℝ, Schedule f g.axis g.periodRate g.angle g.phase T C := by
  obtain ⟨K,hK,hk⟩ := g.punctual
  obtain ⟨L,_,hl⟩ := g.depth
  obtain ⟨B,_,hb⟩ := g.height
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and
    (g.regular_phase.and (g.extrema.and (hk.and (hl.and (hb.and g.impact_iff))))))
  have hc : ContinuousOn g.phase (Ici T) := fun t ht =>
    (hT t ht).2.1.1.continuousAt.continuousWithinAt
  refine ⟨T,max K (max L B),⟨(hT T le_rfl).1,hK.trans_le (le_max_left _ _),hc,?_,
    g.phase_limit,?_,?_,?_,?_,?_⟩⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ici _) hc
    intro t ht
    obtain ⟨hd,hp⟩ := (hT t (interior_subset ht)).2.1
    rwa [hd.deriv]
  · intro t ht
    exact ((hT t ht).2.2.2.1).trans (le_max_left _ _)
  · intro t ht
    exact (hT t ht).2.2.1.1.trans (cos_eq_one_iff _)
  · intro t ht
    exact (hT t ht).2.2.1.2.1.trans cos_eq_neg_one_iff
  · intro t ht hm
    obtain ⟨_,_,h,_,hx,_,hi⟩ := hT t ht
    exact ⟨h.2.2.1 (h.1.mp hm),(hx hm).trans
      ((le_max_left _ _).trans (le_max_right _ _)),hi hm⟩
  intro t ht hm
  obtain ⟨_,_,h,_,_,hx,_⟩ := hT t ht
  exact ⟨h.2.2.2 (h.2.1.mp hm),(hx hm).trans
    ((le_max_right _ _).trans (le_max_right _ _))⟩

end RadialPhase
end Tidal

end ThreeBody.Space
