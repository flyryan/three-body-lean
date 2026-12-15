module

public import ThreeBody.SpaceFlyoutCoulombTangent
public import ThreeBody.SpaceFlyoutCoulombMatching

/-! # Expanding all three edges about a periodic comparison state -/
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
def triple (M : Masses) (W : E) (f : ℝ → Triple3) (t : ℝ) : Edges :=
  (pair (f t),(epoch M W t)⁻¹ • ((f t).2.1-(f t).1),
    (epoch M W t)⁻¹ • ((f t).2.2-(f t).1))

def model (W : E) (X : ℝ → E) (t : ℝ) : Edges := (X t,-W,-W)

lemma scaled_diff (hu : 0 < epoch M W t) :
    epoch M W t • (triple M W f t - model W X t) =
      (epoch M W t • (pair (f t)-X t),
        -((jacobi M f t-epoch M W t • W)+Flyout.right M • pair (f t)),
        -((jacobi M f t-epoch M W t • W)-Flyout.left M • pair (f t))) := by
  unfold triple model
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change epoch M W t • ((epoch M W t)⁻¹ • _ - -W) = _
    rw [smul_sub,smul_inv_smul₀ hu.ne']
    unfold jacobi Flyout.offset
    module
  change epoch M W t • ((epoch M W t)⁻¹ • _ - -W) = _
  rw [smul_sub,smul_inv_smul₀ hu.ne']
  have he : Flyout.left M = 1-Flyout.right M := eq_sub_of_add_eq (Flyout.split M)
  unfold jacobi Flyout.offset pair
  rw [he]
  module

lemma drift {l : Filter ℝ} (hl : l ≤ atTop) (hX : Tendsto X l (𝓝 x))
    (hx : Repeats f X) (hh : Matched f X) (hB : Offset M f W B) :
    Tendsto (fun t => epoch M W t • (triple M W f t-model W X t)) l
      (𝓝 (perturb M B x)) := by
  have ht : Tendsto (fun t => epoch M W t • (pair (f t)-X t)) atTop (𝓝 0) := by
    have hr := (epoch_ratio M W).smul hh
    rw [smul_zero] at hr
    apply hr.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
    rw [smul_smul,div_mul_cancel₀ _ h.ne']
  have hp : Tendsto (fun t => pair (f t)) l (𝓝 x) := by
    simpa only [zero_add,sub_add_cancel] using (hx.agrees.mono_left hl).add hX
  have hb := Tendsto.mono_left hB hl
  have hu := (hb.add (hp.const_smul (Flyout.right M))).neg
  have hv := (hb.sub (hp.const_smul (Flyout.left M))).neg
  apply ((ht.mono_left hl).prodMk_nhds (hu.prodMk_nhds hv)).congr'
  filter_upwards [((epoch_top M W).mono_left hl).eventually (eventually_gt_atTop (0:ℝ))]
    with t h
  exact (scaled_diff h).symm

lemma state_limit {l : Filter ℝ} (hl : l ≤ atTop) (hX : Tendsto X l (𝓝 x))
    (hx : Repeats f X) (hh : Matched f X) (hB : Offset M f W B) :
    Tendsto (triple M W f) l (𝓝 (x,-W,-W)) := by
  have hc : Tendsto (model W X) l (𝓝 (x,-W,-W)) := hX.prodMk_nhds tendsto_const_nhds
  have hs := (((tendsto_inv_atTop_zero.comp (epoch_top M W)).mono_left hl).smul
    (drift hl hX hx hh hB)).add hc
  rw [zero_smul,zero_add] at hs
  apply hs.congr'
  filter_upwards [((epoch_top M W).mono_left hl).eventually (eventually_gt_atTop (0:ℝ))]
    with t h
  rw [Function.comp_apply,inv_smul_smul₀ h.ne',sub_add_cancel]

end Tidal.LongRange

end ThreeBody.Space
