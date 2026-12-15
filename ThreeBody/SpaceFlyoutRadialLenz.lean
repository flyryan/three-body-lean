module

public import ThreeBody.SpaceFlyoutRadialFast

/-! # The eccentricity vector continues through the binary collision -/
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
/-- At a collision the value is minus the common directed unit ray. -/
def lenz (M : Masses) (f : ℝ → Triple3) (t : ℝ) : E :=
  if pair (f t) = 0 then -((𝓝[≠] t).limUnder (fun s => unitEdge (pair (f s))))
  else vector (gm M) (pair (f t)) (pair (deriv f t))

def response (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  reaction (gm M) (pair (f t)) (pair (deriv f t)) (Bounds.field M (f t))

lemma lenz_regular (M : Masses) (ho : Sundman.ordinary (f t)) :
    lenz M f t = vector (gm M) (pair (f t)) (pair (deriv f t)) :=
  ite_eq_right ((ordinary_edges _).mp ho).2.1

lemma lenz_contact (g : Leg M f) (ht : g.T ≤ t) (hz : pair (f t) = 0) :
    ‖lenz M f t‖ = 1 ∧ Tendsto (fun s => unitEdge (pair (f s))) (𝓝[≠] t) (𝓝 (-lenz M f t)) := by
  obtain ⟨_,a,ha,hv⟩ := (g.physical ht).second (sub_eq_zero.mp hz).symm
  have h : Tendsto (fun s => unitEdge (pair (f s))) (𝓝[≠] t) (𝓝 a) := hv
  rw [lenz,ite_eq_left hz,h.limUnder_eq,norm_neg,neg_neg]
  exact ⟨ha,h⟩

lemma lenz_rate (H : Physical M e f t) (ho : Sundman.ordinary (f t)) :
    HasDerivAt (lenz M f) (response M f t) t := by
  obtain ⟨_,hf,hv⟩ := H.regular ho
  have h := pair_deriv hv
  rw [Bounds.relative] at h
  have hh : 0 < ‖pair (f t)‖ := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  have hr : HasDerivAt (fun s => vector (gm M) (pair (f s)) (pair (deriv f s)))
      (response M f t) t := vector_rate (u:=fun s => pair (f s))
        (v:=fun s => pair (deriv f s)) (w:=Bounds.field M (f t)) (gm_pos M) hh
        (pair_deriv hf.hasDerivAt) h
  refine hr.congr_of_eventuallyEq ?_
  filter_upwards [Sundman.ordinary_near H.cont ho] with u hu
  exact lenz_regular M hu

lemma Leg.time_speed (g : Leg M f) (ht : g.T < t) (hz : lengthAt f t = 0) :
    ∀ᶠ s in 𝓝[≠] t, |s-t| * ‖pair (deriv f s)‖ ≤
      BoundedPair.allowance M g.e g.L (gap g g.T) := by
  filter_upwards [g.fast ht hz,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with s hs hs'
  apply (mul_le_mul_of_nonneg_right (hs.trans (abs_real_inner_le_norm _ _)) (norm_nonneg _)).trans
  rw [mul_assoc,←sq]
  exact g.pair_rate hs'.le

lemma Leg.lenz_small (g : Leg M f) (ht : g.T < t) (hz : pair (f t) = 0) :
    Tendsto (fun s => lenz M f s + unitEdge (pair (f s))) (𝓝[≠] t) (𝓝 0) := by
  let K := BoundedPair.allowance M g.e g.L (gap g g.T)
  have h₀ : lengthAt f t = 0 := norm_eq_zero.mpr hz
  have h := BoundedPair.turn_rate g.law (g.inside ht.le) (g.separation_pos ht.le)
  have hm : moment (pair (f t)) (Bounds.field M (f t)) = 0 :=
    norm_le_zero_iff.mp ((moment_le _ _).trans (by rw [hz,norm_zero,zero_mul]))
  rw [hm] at h
  refine squeeze_zero_norm'
    (a:=fun s => ‖_root_.slope (BoundedPair.turn f) t s‖*K/gm M) ?_ ?_
  · filter_upwards [g.time_speed ht h₀, (g.physical ht.le).isolated,
      self_mem_nhdsWithin] with s hs ho hn
    have hp : 0 < |s-t| := abs_pos.mpr (sub_ne_zero.mpr (show s ≠ t from hn))
    rw [lenz_regular M ho,vector_ray (gm_pos M),slope_def_module,BoundedPair.turn_zero h₀,
      sub_zero,norm_smul,norm_inv,Real.norm_eq_abs]
    apply div_le_div_of_nonneg_right _ (gm_pos M).le
    rw [mul_assoc,←div_eq_inv_mul,le_div_iff₀ hp]
    change ‖pair (deriv f s)‖*‖BoundedPair.turn f s‖*|s-t| ≤ ‖BoundedPair.turn f s‖*K
    linarith only [mul_le_mul_of_nonneg_left hs (norm_nonneg (BoundedPair.turn f s))]
  simpa only [norm_zero,zero_mul,zero_div] using (h.tendsto_slope.norm.mul_const K).div_const (gm M)

lemma Leg.lenz_cont (g : Leg M f) (ht : g.T < t) : ContinuousAt (lenz M f) t := by
  by_cases hz : pair (f t) = 0
  · have h := (g.lenz_small ht hz).sub (lenz_contact g ht.le hz).2
    rw [continuousAt_iff_punctured_nhds]
    simpa only [add_sub_cancel_right,zero_sub,neg_neg] using h
  exact (lenz_rate (g.physical ht.le)
    (Ejection.outside_regular (g.separation_pos ht.le) (norm_pos_iff.mpr hz))).continuousAt

end RadialPhase
end Tidal

end ThreeBody.Space
