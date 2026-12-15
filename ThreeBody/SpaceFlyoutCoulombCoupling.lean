module

public import ThreeBody.SpaceFlyoutCoulombReaction

/-! # The transverse torque loses one order of the leading field -/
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

lemma decay_scaled {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℝ → V} (hf : Decay n F) :
    Decay 0 (fun t => t^n • F t) := by
  obtain ⟨b,hb,hh⟩ := hf
  refine ⟨b,hb,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hh] with t ht h
  rw [pow_zero,div_one,norm_smul_of_nonneg (pow_pos ht n).le,mul_comm]
  exact (le_div_iff₀ (pow_pos ht n)).mp h

lemma mul_vanish {p q : ℝ → ℝ} (hp : Tendsto p atTop (𝓝 0)) (hq : Decay 0 q) :
    Tendsto (fun t => p t*q t) atTop (𝓝 0) := by
  obtain ⟨b,_,hb⟩ := hq
  refine squeeze_zero_norm' (a:=fun t => ‖p t‖*b) ?_ ?_
  · filter_upwards [hb] with t ht
    rw [pow_zero,div_one] at ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  simpa only [norm_zero,zero_mul] using hp.norm.mul_const b

variable (g : Frame M f)

lemma Frame.compact : IsCompact (range g.model) :=
  g.period.compact_of_continuous g.period_pos.ne'
    (RadialPhase.radial_cont _ _ _)

lemma Frame.local_length (hl : l ≤ atTop) (hr : Tendsto g.model l (𝓝 r)) :
    Tendsto (lengthAt f) l (𝓝 r) := by
  simpa only [zero_add,sub_add_cancel] using (g.estimate.limit.mono_left hl).add hr

lemma Frame.local_pair (hl : l ≤ atTop) (hr : Tendsto g.model l (𝓝 r)) :
    Tendsto (fun t => pair (f t)) l (𝓝 (r • g.d)) := by
  simpa only [zero_add,sub_add_cancel] using
    (g.repeat.agrees.mono_left hl).add (hr.smul_const g.d)

lemma Frame.coupling_zero (ho : ⟪g.W,g.d⟫ = 0) :
    Tendsto (fun t => coupling M (f t) (g.u t)) atTop (𝓝 0) := by
  apply along g.compact
  intro l hl r hr
  have hx := g.local_pair hl hr
  have hp := (g.travels.mono_left hl).inner (𝕜:=ℝ) hx
  rw [real_inner_smul_right,ho,mul_zero] at hp
  have hi := (tendsto_inv_atTop_zero.comp (g.top.mono_left hl)).mul
    ((hx.norm.pow 2).const_mul (bias M))
  rw [zero_mul] at hi
  have hh := ((g.factor_limit.mono_left hl).const_mul (2*M.G*M.m₁)).mul (hp.add hi)
  rw [zero_add,mul_zero] at hh
  apply hh.congr'
  filter_upwards with t
  rw [coupling,projection,jacobi,real_inner_smul_left,mul_add (g.u t)⁻¹]
  rfl

lemma Frame.weakens (ho : ⟪g.W,g.d⟫ = 0) :
    Tendsto (fun t => g.u t^3 • response M f t) atTop (𝓝 0) := by
  have hj := g.zero.norm
  rw [norm_zero] at hj
  have hv := ((epoch_ratio M g.W).pow 3).mul hj
  rw [mul_zero] at hv
  have hs := mul_vanish hv (decay_scaled g.tide).norm
  have ht := (g.coupling_zero ho).abs.mul g.travels.norm
  rw [abs_zero,zero_mul] at ht
  have hr := (hs.add (mul_vanish ht g.pairs)).const_mul (gm M)⁻¹
  rw [zero_add,mul_zero] at hr
  refine squeeze_zero_norm' ?_ hr
  filter_upwards [g.top.eventually (eventually_gt_atTop (0:ℝ)),
    eventually_gt_atTop (0:ℝ),g.late] with t hu ht he
  apply (scaled_reaction M hu (g.separation_pos he)).trans_eq
  rw [norm_smul_of_nonneg (pow_pos hu _).le,norm_smul_of_nonneg (pow_pos ht _).le,
    div_pow]
  unfold Frame.u
  field_simp

end Tidal.LongRange

end ThreeBody.Space
