module

public import ThreeBody.SpaceFlyoutCoulombTrial

/-! # Cancellation of the oscillatory derivative before integration -/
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
def Bdd (X : ℝ → E) : Prop := ∃ K, ∀ t, ‖X t‖ ≤ K

lemma vanish {k : ℝ → ℝ} (hk : Tendsto k atTop (𝓝 0)) (hx : Bdd X) :
    Tendsto (fun t => k t • X t) atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := hx
  refine squeeze_zero_norm' (a:=fun t => ‖k t‖*b) ?_ ?_
  · filter_upwards with t
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb t) (norm_nonneg _)
  simpa only [norm_zero,zero_mul] using hk.norm.mul_const b

lemma trial_limit (M : Masses) (W C : E) (hz : Bdd Z) (hy : Bdd Y) :
    Tendsto (trial M W C Z Y) atTop (𝓝 0) := by
  have hi (n : ℕ) (hn : n ≠ 0) : Tendsto (fun t => ((epoch M W t)^n)⁻¹)
      atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hn).comp (epoch_top M W))
  simpa only [zero_smul,zero_add] using!
    (((hi 2 (by decide)).smul_const C).add (vanish (hi 3 (by decide)) hz)).add
      (vanish (hi 4 (by decide)) hy)

variable {P₀ P₁ : ℝ → E}

structure Adjusted (q : ℝ) (C : E) (P₀ P₁ Z Y : ℝ → E) : Prop where
  boundZ : Bdd Z
  boundY : Bdd Y
  rateZ : ∀ t, HasDerivAt Z (P₀ t+(2:ℝ) • C) t
  rateY : ∀ t, HasDerivAt Y (P₁ t+(2*q) • C+(3:ℝ) • Z t) t

lemma residual (h : Adjusted (shift M W) C P₀ P₁ Z Y) :
    Tendsto (fun t => (epoch M W t)^4 • deriv (trial M W C Z Y) t -
      (epoch M W t • P₀ t + P₁ t)) atTop (𝓝 0) := by
  let q := shift M W
  have hv : Tendsto (fun t => 2*q*(1-epoch M W t/t)) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero] using ((epoch_ratio M W).const_sub 1).const_mul (2*q)
  have hx : Tendsto (fun t : ℝ => -3*q/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hf : Tendsto (fun t : ℝ => q/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hy := (((hf.const_add 1).const_mul (-4)).div_atTop (epoch_top M W))
  have hh := (((hv.smul_const C).add (vanish hx h.boundZ)).add (vanish hy h.boundY))
  rw [zero_smul,add_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [(epoch_top M W).eventually (eventually_gt_atTop (0:ℝ)),
    eventually_gt_atTop (0:ℝ)] with t hu ht
  rw [(trial_deriv C ht hu (h.rateZ t) (h.rateY t)).deriv,gradient_cancel hu]
  unfold q
  abel

lemma trial_smooth (h : Adjusted (shift M W) C P₀ P₁ Z Y) :
    ∀ᶠ t in atTop, DifferentiableAt ℝ (trial M W C Z Y) t := by
  filter_upwards [(epoch_top M W).eventually (eventually_gt_atTop (0:ℝ)),
    eventually_gt_atTop (0:ℝ)] with t hu ht
  exact (trial_deriv C ht hu (h.rateZ t) (h.rateY t)).differentiableAt

end Tidal.LongRange

end ThreeBody.Space
