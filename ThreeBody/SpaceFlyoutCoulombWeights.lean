module

public import ThreeBody.SpaceFlyoutCoulombForce

/-! # The coefficients of the exterior Jacobi equation -/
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

lemma pull_arm (x : E) (hk : 0 < k) :
    k^3 • pull x = (‖k⁻¹ • x‖^3)⁻¹ • x := by
  rw [pull,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hk).le,smul_smul,
    mul_pow,mul_inv,inv_pow,inv_inv]

lemma force_scaled (M : Masses) (P : Triple3) (hk : 0 < k) :
    k^3 • Flyout.offset M (M.accel P) = (M.G*M.total) •
      (-(weight M P k • Flyout.offset M P) +
        (left M*right M*(weightC P k-weightB P k)) • pair P) := by
  rw [Flyout.offset_accel,smul_comm (k^3),smul_add,smul_comm (k^3) (left M),
    smul_comm (k^3) (right M),pull_arm _ hk,pull_arm _ hk]
  change (M.G*M.total) • (left M • weightB P k • (P.2.1-P.1)+
    right M • weightC P k • (P.2.2-P.1)) = _
  rw [←neg_sub P.1 P.2.1,←neg_sub P.1 P.2.2,Flyout.first M,Flyout.second M,weight]
  module

lemma scale_to_epoch (P : Triple3) (ht : 0 < t) (k : ℝ) :
    armB P k = (t/k) • armB P t ∧ armC P k = (t/k) • armC P t := by
  simp only [armB,armC,smul_smul,show t/k*t⁻¹=k⁻¹ by field_simp,and_self]

variable (g : Frame M f)

lemma Frame.arms : Tendsto (fun t => armB (f t) (g.u t)) atTop (𝓝 (-g.W)) ∧
    Tendsto (fun t => armC (f t) (g.u t)) atTop (𝓝 (-g.W)) := by
  obtain ⟨h₁,h₂⟩ := Average.scaled_vectors g.repeat (g.outer_ray g.outer)
  have h := clock_ratio M g.W
  have hb := h.smul h₁
  have hc := h.smul h₂
  rw [one_smul] at hb hc
  constructor
  · apply hb.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (scale_to_epoch (f t) ht (g.u t)).1.symm
  apply hc.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (scale_to_epoch (f t) ht (g.u t)).2.symm

lemma Frame.weights : Tendsto (fun t => weight M (f t) (g.u t)) atTop (𝓝 ((‖g.W‖^3)⁻¹)) ∧
    Tendsto (fun t => weightC (f t) (g.u t)-weightB (f t) (g.u t)) atTop (𝓝 0) := by
  obtain ⟨h₁,h₂⟩ := g.arms
  have hv := (h₁.norm.pow 3).inv₀ (by rw [norm_neg];exact (pow_pos g.speed _).ne')
  have hw := (h₂.norm.pow 3).inv₀ (by rw [norm_neg];exact (pow_pos g.speed _).ne')
  rw [norm_neg] at hv hw
  constructor
  · have he := (hv.const_mul (left M)).add (hw.const_mul (right M))
    rwa [←add_mul,Flyout.split,one_mul] at he
  simpa only [sub_self] using! hw.sub hv

lemma Frame.factor_limit : Tendsto (fun t => kernelFactor (f t) (g.u t)) atTop
    (𝓝 (3/(2*‖g.W‖^5))) := by
  have hh := Average.secant_cont (X:=E × E) (z:=(-g.W,-g.W))
    continuousAt_fst.norm continuousAt_snd.norm
    (by simpa using g.speed) (by simpa using g.speed)
  have he := hh.tendsto.comp (g.arms.1.prodMk_nhds g.arms.2)
  simpa only [Function.comp_def,norm_neg,Average.same g.speed] using! he

end Tidal.LongRange

end ThreeBody.Space
