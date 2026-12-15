module

public import ThreeBody.SpaceFlyoutShootPlane

/-! # A planar shooting test using a bound on the remaining torque -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
lemma component (x : E) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

namespace Launch

variable (g : Launch M Q Vf)

lemma from_initial {u : ℝ} (h : g.admissible L v u) (hv : 0 < v) :
    |g.finalSpin u 2 - spin Q (Vf u) 2| ≤ angularCost M L v / (‖Flyout.offset M Q‖ - L)^2 := by
  have hi := g.final_value h
  obtain ⟨w,hw,hl⟩ := h
  have H := g.maximal u
  obtain ⟨J,hJ,hb⟩ := hl.spin_limit H.flight
  have hm := hb 0 le_rfl
  rw [BoundedPair.turn,clearance,rho,H.position,H.velocity.deriv] at hm
  rw [tendsto_nhds_unique hi hJ]
  refine ((component (J - spin Q (Vf u)) 2).trans hm).trans ?_
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold angularCost
  exact div_le_div_of_nonneg_left (by have hg := M.grav; have hm := M.h₁; positivity) hv hw

/-- A family crossing the torque margin has a point of zero limiting
spin. Only the two endpoint signs and a local uniform escape estimate
are required. No lower bound on any intervening pericenter is used. -/
theorem aim (hv : 0 < v) (ha : a ≤ b) (hq : planar Q)
    (hp : ∀ u ∈ Icc a b, planar (Vf u))
    (he : ∀ u ∈ Icc a b, ∀ᶠ w in 𝓝 u, g.admissible L v w)
    (hl : spin Q (Vf a) 2 < -(angularCost M L v / (‖Flyout.offset M Q‖ - L)^2))
    (hr : angularCost M L v / (‖Flyout.offset M Q‖ - L)^2 < spin Q (Vf b) 2) :
    ∃ u ∈ Ioo a b, Tendsto (BoundedPair.turn (g.orbitAt u)) atTop (𝓝 0) := by
  let F := fun u => g.finalSpin u 2
  have hc : ContinuousOn F (Icc a b) :=
    fun u hu => ((proj_cont 2).continuousAt.comp (g.final_cont hv (he u hu))).continuousWithinAt
  have hx : F a < 0 := by
    have hh := (abs_le.mp (g.from_initial (he a ⟨le_rfl,ha⟩).self_of_nhds hv)).2
    unfold F
    linarith only [hl,hh]
  have hy : 0 < F b := by
    have hh := (abs_le.mp (g.from_initial (he b ⟨ha,le_rfl⟩).self_of_nhds hv)).1
    unfold F
    linarith only [hr,hh]
  obtain ⟨u,hu,hf⟩ := intermediate_value_Ioo ha hc (show (0:ℝ) ∈ Ioo (F a) (F b) from ⟨hx,hy⟩)
  have had := (he u (Ioo_subset_Icc_self hu)).self_of_nhds
  have hi := g.final_value had
  obtain ⟨w,_,ht⟩ := had
  rw [planar_limit (g.maximal u) hq (hp u (Ioo_subset_Icc_self hu)) ht.future hi hf] at hi
  exact ⟨u,hu,hi⟩

end Launch

end Shooting
end Tidal

end ThreeBody.Space
