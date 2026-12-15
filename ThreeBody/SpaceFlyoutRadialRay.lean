module

public import ThreeBody.SpaceFlyoutRadialSpatial

/-! # Characterizing escape using positions alone -/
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
/-- Integrating a limiting velocity on a ray. The curve need only be
differentiable sufficiently far out. -/
lemma limiting_ray {x v : ℝ → E} {W : E}
    (hx : ∀ᶠ t in atTop, HasDerivAt x (v t) t) (hv : Tendsto v atTop (𝓝 W)) :
    Tendsto (fun t => t⁻¹ • x t) atTop (𝓝 W) := by
  let z : ℝ → E := fun t => x t - t • W
  have hd : ∀ᶠ t in atTop, HasDerivAt z (v t - W) t := by
    filter_upwards [hx] with t ht
    have h := ht.sub ((hasDerivAt_id' t).smul_const W)
    rw [one_smul] at h
    exact h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := _root_.half_pos hε
  obtain ⟨s,hs⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and
    (hd.and (Metric.tendsto_nhds.mp hv (ε/2) he)))
  have hp : 0 < s := (hs s le_rfl).1
  have ht : Tendsto (fun t : ℝ => ‖z s‖/t) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  filter_upwards [eventually_ge_atTop s,ht.eventually (gt_mem_nhds he)] with t hst hu
  have htp := hp.trans_le hst
  have h₁ := norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun u => v u-W)
    (a := s) (b := t) (C := ε/2) (fun u hu => (hs u hu.1).2.1.hasDerivWithinAt)
    (fun u h => (dist_eq_norm _ _).symm.trans_le (hs u h.1).2.2.le) t (right_mem_Icc.mpr hst)
  rw [dist_eq_norm,show t⁻¹ • x t - W = t⁻¹ • z t by
    rw [show z t = x t - t • W from rfl,smul_sub,inv_smul_smul₀ htp.ne'],
    norm_smul_of_nonneg (inv_pos.mpr htp).le,inv_mul_lt_iff₀ htp]
  have h₂ := (div_lt_iff₀ htp).mp hu
  linarith only [h₁,h₂,norm_le_norm_sub_add (z t) (z s),mul_pos he hp]

lemma Leg.outer_ray (g : Leg M f) (h : Tendsto (deriv (jacobi M f)) atTop (𝓝 w)) :
    Tendsto (fun t => t⁻¹ • jacobi M f t) atTop (𝓝 w) :=
  limiting_ray (g.late.mono fun _ ht =>
    (Ejection.spectator_diff (g.physical ht) (g.separation_pos ht)).hasDerivAt) h

/-- A complete future with nonzero asymptotic velocity in relative position.
No hypotheses on derivatives or a separation floor. -/
def Linear (M : Masses) (D : Set ℝ) (f : ℝ → Triple3) : Prop :=
  (∀ᶠ t in atTop, t ∈ D) ∧
    ∃ w : E, 0 < ‖w‖ ∧ Tendsto (fun t => t⁻¹ • jacobi M f t) atTop (𝓝 w)

lemma linear_of_outcome (H : Ejection.Journey M e D f) (i : Outcome D f) : Linear M D f := by
  obtain ⟨g,_,hd⟩ := leg_of_outcome H i
  obtain ⟨W,hW,hw,_⟩ := g.tail.velocity_limit g.law
  exact ⟨g.late.mono fun _ ht => hd ▸ g.inside ht,W,g.tail.pace.trans_le hw,g.outer_ray hW⟩

lemma Linear.escape (h : Linear M D f) (hb : ∀ᶠ t in atTop, lengthAt f t ≤ B) :
    Outcome D f := by
  obtain ⟨hd,W,hw,ht⟩ := h
  have hp : 0 < ‖W‖/4 := by positivity
  have hh := ht.norm.eventually (lt_mem_nhds (show ‖W‖/2 < ‖W‖ by linarith only [hw]))
  have he : Tendsto (fun t : ℝ => ‖W‖/4*t) atTop atTop :=
    tendsto_id.const_mul_atTop hp
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hd.and (hb.and (hh.and
    ((eventually_gt_atTop (0:ℝ)).and (he.eventually (eventually_ge_atTop B))))))
  refine ⟨⟨T,_,hp,fun _ ht => (hT _ ht).1,?_⟩,T,max 1 B,lt_of_lt_of_le one_pos
    (le_max_left _ _),fun _ ht => (hT _ ht).2.1.trans (le_max_right _ _)⟩
  intro t h'
  obtain ⟨_,hx,hu,hv,hh'⟩ := hT t h'
  rw [norm_smul_of_nonneg (inv_pos.mpr hv).le,lt_inv_mul_iff₀ hv] at hu
  have hi : rho M f t - separation (f t) ≤ B := by
    change Detection.outerRadius M (f t) - separation (f t) ≤ B
    linarith only [(abs_le.mp (Ejection.near_pair M (f t))).1,
      show innerRadius (f t) ≤ B from hx]
  change t * (‖W‖/2) < rho M f t at hu
  linarith only [hi,hu,hh']

end RadialPhase
end Tidal

end ThreeBody.Space
