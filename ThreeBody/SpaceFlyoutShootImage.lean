module

public import ThreeBody.SpaceFlyoutShootBundle
public import ThreeBody.SpaceFlyoutShootDisk

/-! # Continuity and simultaneous targeting of two spin components -/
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
namespace Bundle
variable {X : Type} [PseudoMetricSpace X] {V : X → Triple3}
  (g : Bundle X M Q V) {u : X}

def limit (u : X) := (g.row u).finalSpin 0

lemma fixed (u : X) (hs : 0 ≤ s) :
    ContinuousAt (fun x => (g.row x).state 0 s) u ∧
    ContinuousAt (fun x => (g.row x).time 0 s) u :=
  variation (A:=fun x => M.energyOf Q (V x)) (Z:=fun x => (g.row x).state 0)
    (fun x => ((g.row x).starts 0).motion) g.energy.continuousAt g.initial.continuousAt hs

theorem continuous (hv : 0 < v)
    (ha : ∀ᶠ b in 𝓝 u, (g.row b).admissible L v 0) : ContinuousAt g.limit u := by
  obtain ⟨_,_,hs⟩ := ha.self_of_nhds
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨T,hT,ht⟩ := Launch.late_error M L hv hp
  obtain ⟨s,hs,hq,ho⟩ := (g.row u).late_read 0 hs.future T
  obtain ⟨hc,hd⟩ := g.fixed u hs
  have hr := (reading_cont M ho).comp (f:=fun b => (g.row b).state 0 s) hc
  have hi := ((g.row u).uniform ha.self_of_nhds hv (hT.trans hq)).trans_lt (ht _ hq)
  rw [(g.row u).read _ ho] at hi
  have hvol := (vol_continuous.continuousAt.comp hc).eventually (lt_mem_nhds ho)
  filter_upwards [ha,hvol,hd.eventually (lt_mem_nhds hq),
    Metric.tendsto_nhds.mp hr.tendsto _ hp] with b hb hvb htb he
  have hk := ((g.row b).uniform hb hv (hT.trans htb)).trans_lt (ht _ htb)
  rw [(g.row b).read _ hvb] at hk
  have he' := dist_triangle ((g.row b).finalSpin 0) (reading M ((g.row b).state 0 s))
    ((g.row u).finalSpin 0)
  have hf := dist_triangle (reading M ((g.row b).state 0 s)) (reading M ((g.row u).state 0 s))
    ((g.row u).finalSpin 0)
  rw [dist_comm (reading M ((g.row u).state 0 s))] at hf
  dsimp only [Function.comp_apply] at he
  rw [←dist_eq_norm] at hi hk
  unfold limit
  linarith only [he',hf,he,hi,hk]

def dial (x : E) : ℂ := ⟨x 2,-x 1⟩

lemma dial_cont : Continuous dial := by
  rw [show dial = (fun x : E => (x 2 : ℂ) - (x 1:ℂ)*Complex.I) by
    funext x; apply Complex.ext <;> simp [dial]]
  exact (Complex.continuous_ofReal.comp (proj_cont 2)).sub
    ((Complex.continuous_ofReal.comp (proj_cont 1)).mul continuous_const)

lemma dial_bound (x y : E) : ‖dial x - dial y‖ ≤ ‖x-y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm,Complex.normSq_apply,norm3]
  simp [dial]
  nlinarith [sq_nonneg (x 0 - y 0)]

lemma error (hv : 0 < v) (ha : (g.row u).admissible L v 0) :
    ‖dial (g.limit u) - dial (spin Q (V u))‖ ≤ angularCost M L v / (‖Flyout.offset M Q‖ - L)^2 := by
  apply (dial_bound _ _).trans
  have hi := (g.row u).final_value ha
  obtain ⟨w,hw,hl⟩ := ha
  have H := (g.row u).maximal 0
  obtain ⟨J,hJ,hb⟩ := hl.spin_limit H.flight
  have hm := hb 0 le_rfl
  rw [BoundedPair.turn,clearance,rho,H.position,H.velocity.deriv] at hm
  rw [limit,tendsto_nhds_unique hi hJ]
  refine hm.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  unfold angularCost
  exact div_le_div_of_nonneg_left (by have hg := M.grav; have hm := M.h₁; positivity) hv hw

theorem two {V : ℂ → Triple3} (G : Bundle ℂ M Q V) (hv : 0 < v)
    (he : ∀ z : ℂ, ‖z‖ < b → (G.row z).admissible L v 0)
    (hr : 0 < r) (hR : r < b) (hx : ∀ z : ℂ, dial (spin Q (V z)) = z)
    (ha : angularCost M L v / (‖Flyout.offset M Q‖ - L)^2 < r) :
    ∃ z : ℂ, ‖z‖ < b ∧ dial (G.limit z) = 0 := by
  apply disk_target (F := fun z => dial (G.limit z)) hr hR
  · intro z hz
    have hh := (mem_ball_zero_iff.mp hz)
    have hi : ∀ᶠ w in 𝓝 z, (G.row w).admissible L v 0 :=
      (continuous_norm.continuousAt.eventually (gt_mem_nhds hh)).mono fun _ hw => he _ hw
    exact (dial_cont.continuousAt.comp (G.continuous hv hi)).continuousWithinAt
  intro z hz
  simpa only [hx] using (G.error hv (he z (hz.trans_lt hR))).trans_lt ha

end Bundle

end Shooting
end Tidal

end ThreeBody.Space
