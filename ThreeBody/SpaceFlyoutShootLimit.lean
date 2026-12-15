module

public import ThreeBody.SpaceFlyoutShootRead

/-! # Continuity of the final angular momentum through regularized encounters -/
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
namespace Launch
variable (g : Launch M Q Vf)

def admissible (L v u : ℝ) : Prop :=
  ∃ w, v ≤ w ∧ Tail M (family M Q Vf u) L (g.live u) (g.orbitAt u) 0 w

def finalSpin (u : ℝ) : E := atTop.limUnder (BoundedPair.turn (g.orbitAt u))

lemma final_value {u : ℝ} (h : g.admissible L v u) :
    Tendsto (BoundedPair.turn (g.orbitAt u)) atTop (𝓝 (g.finalSpin u)) := by
  obtain ⟨w,_,hw⟩ := h
  obtain ⟨_,hi,_⟩ := hw.spin_limit (g.maximal u).flight
  rwa [finalSpin,hi.limUnder_eq]

lemma uniform {u : ℝ} (h : g.admissible L v u) (hv : 0 < v) (ht : 0 < t) :
    ‖g.finalSpin u-BoundedPair.turn (g.orbitAt u) t‖ ≤ angularCost M L v / (v*t)^2 := by
  have hi := g.final_value h
  obtain ⟨w,hw,hl⟩ := h
  obtain ⟨J,hJ,hb⟩ := hl.spin_limit (g.maximal u).flight
  rw [tendsto_nhds_unique hi hJ]
  have hd : v*t ≤ clearance M L (g.orbitAt u) t := by
    rw [clearance]
    linarith only [hl.grows t ht.le,hl.far,mul_le_mul_of_nonneg_right hw ht.le]
  apply (hb t ht.le).trans
  refine div_le_div₀ (BoundedPair.angularCost_pos M hl.pos hv).le ?_ (sq_pos_of_pos (mul_pos hv ht))
    (pow_le_pow_left₀ (mul_pos hv ht).le hd 2)
  unfold angularCost
  exact div_le_div_of_nonneg_left (by have hg := M.grav; have hm := M.h₁; positivity) hv hw

lemma late_error (M : Masses) (L : ℝ) (hv : 0 < v) (hd : 0 < d) :
    ∃ T : ℝ, 0 < T ∧ ∀ t > T, angularCost M L v / (v*t)^2 < d := by
  have hi : Tendsto (fun t : ℝ => (v*t)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (tendsto_id.const_mul_atTop hv)
  have he : Tendsto (fun t : ℝ => angularCost M L v / (v*t)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hi
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and
    (he.eventually (gt_mem_nhds hd)))
  exact ⟨T,(hT T le_rfl).1,fun t ht => (hT t ht.le).2⟩

/-- Hold one late, regularized time fixed. The comparison point may be
chosen after any finite number of contacts, and the physical clocks of
neighboring launches need not agree there. -/
lemma final_cont {u : ℝ} (hv : 0 < v) (ha : ∀ᶠ b in 𝓝 u, g.admissible L v b) :
    ContinuousAt g.finalSpin u := by
  have h := ha.self_of_nhds
  obtain ⟨_,_,hs⟩ := h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨T,hT,ht⟩ := late_error M L hv hp
  obtain ⟨s,hs,hq,ho⟩ := g.late_read u hs.future T
  obtain ⟨hc,hd⟩ := g.variation u hs
  have hr := (reading_cont M ho).comp (f:=fun b => g.state b s) hc
  have hi := (g.uniform ha.self_of_nhds hv (hT.trans hq)).trans_lt (ht _ hq)
  rw [g.read _ ho] at hi
  have hvol := (vol_continuous.continuousAt.comp hc).eventually (lt_mem_nhds ho)
  filter_upwards [ha,hvol,hd.eventually (lt_mem_nhds hq),
    Metric.tendsto_nhds.mp hr.tendsto _ hp] with b hb hvb htb he
  have hk := (g.uniform hb hv (hT.trans htb)).trans_lt (ht _ htb)
  rw [g.read _ hvb] at hk
  have he' := dist_triangle (g.finalSpin b) (reading M (g.state b s)) (g.finalSpin u)
  have hf := dist_triangle (reading M (g.state b s)) (reading M (g.state u s)) (g.finalSpin u)
  rw [dist_comm (reading M (g.state u s))] at hf
  dsimp only [Function.comp_apply] at he
  rw [←dist_eq_norm] at hi hk
  linarith only [he',hf,he,hi,hk]

end Launch

end Shooting
end Tidal

end ThreeBody.Space
