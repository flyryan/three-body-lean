module

public import ThreeBody.SpaceFlyoutCoulombDip

/-! # First correction to the inverse-cube divided difference -/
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
open RadialPhase (lenz reaction response Leg Close instant)
open Scattering (Decay Tracks)
open Flyout (left right)
open Average (secant)
variable {l : Filter ℝ} {k : ℝ}

def factor (X : Edges) := secant ‖X.2.1‖ ‖X.2.2‖

lemma factor_diff (x : E) (hw : 0 < ‖W‖) :
    ContDiffAt ℝ 1 factor (x,-W,-W) := by
  let x₀ : Edges := (x,-W,-W)
  have hm : ContDiffAt ℝ 1 (fun u : Edges => u.2.1) x₀ := by fun_prop
  have hn : ContDiffAt ℝ 1 (fun u : Edges => u.2.2) x₀ := by fun_prop
  have he := neg_ne_zero.mpr (norm_pos_iff.mp hw)
  have hu := hm.norm ℝ he
  have hv := hn.norm ℝ he
  unfold factor secant
  exact (((hu.pow 2).add (hu.mul hv)).add (hv.pow 2)).div
    (((hu.add hv).mul (hu.pow 3)).mul (hv.pow 3)) (by simp only [x₀,norm_neg]; positivity)

lemma factor_rate (M : Masses) (B x : E) (hw : 0 < ‖W‖) (ho : ⟪W,x⟫ = 0) :
    HasDerivAt (fun s : ℝ => factor ((x,-W,-W)+s • perturb M B x))
      (-15*⟪W,B⟫/(2*‖W‖^7)) 0 := by
  have ha : (B+right M • x)+(B-left M • x) =
      (2:ℝ) • (B+bias M • x) := by
    unfold bias
    module
  simpa only [factor,perturb,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,
    smul_neg,←neg_add,norm_neg,inner_add_right,real_inner_smul_right,ho,mul_zero,add_zero]
    using edges_rate hw ha

variable (g : Frame M f)

lemma Frame.factor_expansion (hl : l ≤ atTop) (hr : Tendsto g.model l (𝓝 r))
    (ho : ⟪g.W,g.d⟫ = 0) :
    Tendsto (fun t => g.u t*(kernelFactor (f t) (g.u t)-3/(2*‖g.W‖^5))) l
      (𝓝 (-15*⟪g.W,g.B⟫/(2*‖g.W‖^7))) := by
  have hx := hr.smul_const g.d
  have hm : Tendsto (model g.W (fun t => g.model t • g.d)) l
      (𝓝 (r • g.d,-g.W,-g.W)) := hx.prodMk_nhds tendsto_const_nhds
  have hh := match_close g.ray.close
  have hv := first_variation (factor_diff _ g.speed) (factor_rate M g.B (r • g.d)
    g.speed (by rw [real_inner_smul_right,ho,mul_zero]))
    (state_limit hl hx g.repeat hh g.endpt) hm (LongRange.drift hl hx g.repeat hh g.endpt)
  simpa only [model,factor,norm_neg,Average.same g.speed,smul_eq_mul] using! hv

end Tidal.LongRange

end ThreeBody.Space
