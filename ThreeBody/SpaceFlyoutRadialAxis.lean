module

public import ThreeBody.SpaceFlyoutRadialLenz

/-! # Convergence of the three-dimensional direction across impacts -/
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
namespace Leg
variable (g : Leg M f)

lemma response_cont (ht : g.T < t) (hz : pair (f t) = 0) :
    ContinuousAt (response M f) t := by
  let K := BoundedPair.allowance M g.e g.L (gap g g.T)
  have hn : lengthAt f t = 0 := norm_eq_zero.mpr hz
  have hv := BoundedPair.field_continuous (g.physical ht.le) (g.separation_pos ht.le)
  have hy : response M f t = 0 := by
    apply norm_le_zero_iff.mp
    apply (reaction_bound (gm_pos M) _ _ _).trans
    rw [hz,norm_zero,zero_mul,mul_zero,zero_mul]
  rw [ContinuousAt,hy]
  refine squeeze_zero_norm' (a:=fun s => 4/gm M * √(lengthAt f s * K) *
    ‖Bounds.field M (f s)‖) ?_ ?_
  · filter_upwards [lt_mem_nhds ht] with s hs
    apply (reaction_bound (gm_pos M) _ _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) (gm_pos M).le)
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (g.pair_rate hs.le) (norm_nonneg _)
  have h := ((g.length_cont ht.le).mul (continuousAt_const (y:=K))).sqrt.tendsto
  simpa only [Pi.mul_apply,hn,zero_mul,Real.sqrt_zero,mul_zero] using
    (h.const_mul (4/gm M)).mul hv.norm.tendsto

/-- The ordinary eccentricity equation holds with derivative zero at an
impact, with the limiting vector prescribed by the common direction. -/
theorem vector_deriv (ht : g.T < t) : HasDerivAt (lenz M f) (response M f t) t := by
  have hh := g.physical ht.le
  by_cases hz : pair (f t) = 0
  · apply BoundedPair.patch_rate (g:=response M f) (g.lenz_cont ht) (g.response_cont ht hz)
    filter_upwards [hh.isolated,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with u ho hu
    exact lenz_rate (g.physical hu.le) ho
  exact lenz_rate hh (Ejection.outside_regular (g.separation_pos ht.le) (norm_pos_iff.mpr hz))

include g in
lemma reaction_decay : Decay 3 (response M f) := by
  apply ((g.pairs.const_mul (4/gm M)).mul g.tide.norm).dom
  filter_upwards with t
  exact (reaction_bound (gm_pos M) _ _ _).trans (le_abs_self _)

include g in
theorem vector_limit : ∃ A : E, Tendsto (lenz M f) atTop (𝓝 A) ∧
    Tracks 2 (lenz M f) (fun _ => A) :=
  integrate (n:=2) (by decide) ((eventually_gt_atTop g.T).mono
    fun _ ht => g.vector_deriv ht) g.reaction_decay

lemma vector_energy (ht : g.T ≤ t) :
    ‖lenz M f t‖^2 = 1 + 2*instant M g.e f t * ‖BoundedPair.turn f t‖^2/(gm M)^2 := by
  by_cases hz : pair (f t) = 0
  · have h₀ : lengthAt f t = 0 := norm_eq_zero.mpr hz
    rw [BoundedPair.turn_zero h₀,norm_zero,(lenz_contact g ht hz).1]
    ring
  have hp := norm_pos_iff.mpr hz
  have ho := Ejection.outside_regular (g.separation_pos ht) hp
  rw [lenz_regular M ho,instant_eq (g.physical ht) ho]
  exact vector_norm (gm_pos M) hp _

lemma vector_dist (ht : g.T ≤ t) :
    ‖pair (f t) + lengthAt f t • lenz M f t‖ =
      (lengthAt f t * ‖pair (deriv f t)‖)*‖BoundedPair.turn f t‖/gm M := by
  by_cases hz : pair (f t) = 0
  · rw [hz,show lengthAt f t = 0 from norm_eq_zero.mpr hz]
    simp
  have hp := norm_pos_iff.mpr hz
  have ho := Ejection.outside_regular (g.separation_pos ht) hp
  have hh : lengthAt f t • unitEdge (pair (f t)) = pair (f t) :=
    smul_inv_smul₀ hp.ne' _
  rw [add_comm,←hh,←smul_add,norm_smul,
    Real.norm_of_nonneg (show 0 ≤ lengthAt f t from norm_nonneg _),
    lenz_regular M ho,vector_ray (gm_pos M),BoundedPair.turn,spin]
  ring

end Leg

end RadialPhase
end Tidal

end ThreeBody.Space
