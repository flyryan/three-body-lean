module

public import ThreeBody.SpaceFlyoutCoulombAcceleration

/-! # Convergence of the renormalized position intercept -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
lemma converges (hd : ∀ᶠ v in atTop, HasDerivAt X (Y v) v)
    (hy : Tendsto (fun v : ℝ => v^2 • Y v) atTop (𝓝 0)) :
    ∃ B, Tendsto X atTop (𝓝 B) := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and
    (hd.and (Metric.tendsto_nhds.mp hy 1 one_pos)))
  have hp : ∀ t ≥ s, 0 < t := fun t ht => (hs t ht).1
  have hh (t : ℝ) (ht : s ≤ t) : ∃ w, HasDerivAt X w t ∧ ‖w‖ ≤ 1/t^2 := by
    obtain ⟨hx,hv,hb⟩ := hs t ht
    rw [dist_zero_right,norm_smul_of_nonneg (sq_nonneg _),mul_comm] at hb
    exact ⟨_,hv,(le_div_iff₀ (by positivity)).mpr hb.le⟩
  obtain ⟨B,hB,_⟩ := BoundedPair.power_tail (p:=fun t => t) (q:=fun _ => 1)
    (n:=1) one_pos one_pos one_pos hp tendsto_id (fun _ _ => le_rfl)
    (fun t _ => hasDerivAt_id' t) hh
  exact ⟨B,hB⟩

def intercept (M : Masses) (f : ℝ → Triple3) (W : E) (t : ℝ) :=
  jacobi M f t - t • deriv (jacobi M f) t - log t • (shift M W • W)

lemma intercept_deriv (H : Flight M e D f) (h : Outcome D f) (W : E) :
    ∀ᶠ v in atTop, HasDerivAt (fun s : ℝ => intercept M f W (s^2))
      ((-2/v) • ((v^2)^2 • force M f (v^2) + shift M W • W)) v := by
  filter_upwards [sq_top.eventually (motion H h),eventually_gt_atTop (0:ℝ)] with v hh hv
  have hd := (hh.1.sub ((hasDerivAt_id' (v^2)).smul hh.2)).sub
    ((Real.hasDerivAt_log (sq_pos_of_pos hv).ne').smul_const (shift M W • W))
  have hl : HasDerivAt (intercept M f W)
      (-(v^2 • force M f (v^2)) - (v^2)⁻¹ • (shift M W • W)) (v^2) := by
    convert! hd using 1
    module
  convert! hl.scomp (h:=fun s : ℝ => s^2) v (sq_rate v) using 1
  rw [smul_add,smul_sub,smul_neg,smul_smul,smul_smul (2*v),smul_smul (2*v)]
  rw [show 2*v*(v^2)⁻¹= -(-2/v) by field_simp,
    show -2/v*(v^2)^2= -(2*v*v^2) by field_simp]
  module

lemma intercept_limit (H : Flight M e D f) (h : Outcome D f) (hx : Repeats f X)
    (hw : 0 < ‖W‖) (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W)) :
    ∃ B, Tendsto (intercept M f W) atTop (𝓝 B) := by
  have he := (force_error H h hx hw hW).const_smul (-2:ℝ)
  rw [smul_zero] at he
  obtain ⟨B,hB⟩ := converges (intercept_deriv H h W) (by
    apply he.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
    rw [smul_smul,smul_smul (v^2),show v^2*(-2/v)= -2*v by field_simp])
  refine ⟨B,(hB.comp Real.tendsto_sqrt_atTop).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Function.comp_def,Real.sq_sqrt ht.le]

end Tidal.LongRange

end ThreeBody.Space
