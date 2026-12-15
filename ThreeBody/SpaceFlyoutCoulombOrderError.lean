module

public import ThreeBody.SpaceFlyoutCoulombOrder

/-! # Cancellation of the mean in the derivative of the two-term trial -/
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
variable {p p₁ : ℝ → E}

lemma series_error (M : Masses) (W : E) (hz : Bdd Z) (hy : Bdd Y)
    (dz : ∀ t, HasDerivAt Z (p t) t)
    (dy : ∀ t, HasDerivAt Y (p₁ t + (n:ℝ) • Z t) t) :
    Tendsto (fun t => (epoch M W t)^(n+1) • deriv (seriesPair M W n Z Y) t -
      (epoch M W t • p t + p₁ t)) atTop (𝓝 0) := by
  let q := shift M W
  have hp : Tendsto (fun t : ℝ => q/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hv := hp.const_mul (-(n:ℝ))
  rw [mul_zero] at hv
  have hw := ((hp.const_add 1).const_mul (-((n+1:ℕ):ℝ))).div_atTop (epoch_top M W)
  have hh := (vanish hv hz).add (vanish hw hy)
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [(epoch_top M W).eventually (eventually_gt_atTop (0:ℝ)),
    eventually_gt_atTop (0:ℝ)] with t hu ht
  rw [(series_rate n ht hu (dz t) (dy t)).deriv,series_scale hu]
  unfold q
  module

lemma series_difference (hn : 0 < n) (hz : Bdd Z) (hy : Bdd Y)
    (dz : ∀ t, HasDerivAt Z (p t) t)
    (dy : ∀ t, HasDerivAt Y (p₁ t + (n:ℝ) • Z t) t)
    (hj : Tendsto J atTop (𝓝 0)) (hs : ∀ᶠ t in atTop, DifferentiableAt ℝ J t)
    (he : Tendsto (fun t => epoch M W t •
      ((epoch M W t)^n • deriv J t-p t)-p₁ t) atTop (𝓝 0)) :
    Tendsto (fun t => (epoch M W t)^n • (J t-seriesPair M W n Z Y t)) atTop (𝓝 0) := by
  apply change_power (b:=fun t => t) n tendsto_id (epoch_ratio M W)
  apply tail_zero (n:=n) (Y:=fun t => deriv J t-deriv (seriesPair M W n Z Y) t) hn
  · simpa only [sub_self] using hj.sub (series_vanish M W hn hz hy)
  · filter_upwards [hs,(epoch_top M W).eventually (eventually_gt_atTop (0:ℝ)),
      eventually_gt_atTop (0:ℝ)] with t ht hu hp
    exact ht.hasDerivAt.sub (series_rate n hp hu (dz t) (dy t)).differentiableAt.hasDerivAt
  apply change_power (b:=epoch M W) (n+1) (epoch_top M W) (clock_ratio M W)
  have hh := he.sub (series_error M W hz hy dz dy)
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards with t
  rw [smul_sub,smul_smul,←pow_succ',smul_sub]
  abel

end Tidal.LongRange

end ThreeBody.Space
