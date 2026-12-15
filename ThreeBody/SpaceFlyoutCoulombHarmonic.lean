module

public import ThreeBody.SpaceFlyoutCoulombOrderError

/-! # The periodic fourth-order angular momentum with a nonoscillating correction -/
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

theorem oscillatory_tail (hn : 0 < n) (hz : Bdd Z) (dz : ∀ t, HasDerivAt Z (p t) t)
    (hy : Cancels (fun t => p₁ t+(n:ℝ) • Z t))
    (hj : Tendsto J atTop (𝓝 0)) (hs : ∀ᶠ t in atTop, DifferentiableAt ℝ J t)
    (he : Tendsto (fun t => epoch M W t •
      ((epoch M W t)^n • deriv J t-p t)-p₁ t) atTop (𝓝 0)) :
    Tendsto (fun t => (epoch M W t)^n • J t - Z t) atTop (𝓝 0) := by
  obtain ⟨Y,hY,dy⟩ := hy
  have hi : Tendsto (fun t => (epoch M W t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (epoch_top M W)
  have hh := (series_difference hn hz hY dz dy hj hs he).add (vanish hi hY)
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [(epoch_top M W).eventually (eventually_gt_atTop (0:ℝ))] with t ht
  unfold seriesPair
  generalize epoch M W t = u at *
  rw [smul_sub,smul_add,smul_inv_smul₀ (pow_pos ht n).ne',smul_smul,
    show u^n*(u^(n+1))⁻¹=u⁻¹ by rw [pow_succ];field_simp]
  abel

variable (g : Frame M f)

theorem Frame.spin_refined (ho : ⟪g.W,g.d⟫ = 0)
    (hz : projected M g.axis g.B g.d = 0) :
    Tendsto (fun t => g.u t^4 • BoundedPair.turn f t - swell g t) atTop (𝓝 0) := by
  apply oscillatory_tail (M:=M) (W:=g.W) (n:=4) (p₁:=fun t => fifth g (g.model t))
    (by decide) g.swell_bound (g.swell_rate hz) _ g.zero _ (g.torque_refined ho)
  · norm_num
    exact g.fifth_cancel hz
  filter_upwards [Average.apart g.tail.outcome] with t ht
  exact (BoundedPair.turn_rate g.law ht.1 ht.2).differentiableAt

end Tidal.LongRange

end ThreeBody.Space
