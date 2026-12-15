module

public import ThreeBody.SpaceFlyoutCoulombResidual

/-! # Integrating two orders with a logarithmic change of scale -/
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
lemma change_power {a b : ℝ → ℝ} (n : ℕ) (hb : Tendsto b atTop atTop)
    (hr : Tendsto (fun t => a t/b t) atTop (𝓝 1))
    (hp : Tendsto (fun t => (b t)^n • X t) atTop (𝓝 C)) :
    Tendsto (fun t => (a t)^n • X t) atTop (𝓝 C) := by
  have hh := (hr.pow n).smul hp
  rw [one_pow,one_smul] at hh
  apply hh.congr'
  filter_upwards [hb.eventually (eventually_gt_atTop (0:ℝ))] with t ht
  rw [smul_smul,div_pow,div_mul_cancel₀ _ (pow_pos ht n).ne']

/-- In the corrected time the second coefficient is a bounded function. -/
def Second (M : Masses) (W U C : E) (J Z : ℝ → E) : Prop :=
  Bdd Z ∧ Tendsto (fun t => epoch M W t • ((epoch M W t)^2 • (J t-U)-C)-Z t) atTop (𝓝 0)

variable {P₀ P₁ : ℝ → E}

lemma residual_limit (ha : Adjusted (shift M W) C P₀ P₁ Z Y)
    (hj : Tendsto J atTop (𝓝 U)) (hs : ∀ᶠ t in atTop, DifferentiableAt ℝ J t)
    (he : Tendsto (fun t => epoch M W t •
      ((epoch M W t)^3 • deriv J t-P₀ t)-P₁ t) atTop (𝓝 0)) :
    Tendsto (fun t => (epoch M W t)^3 • (J t-U-trial M W C Z Y t)) atTop (𝓝 0) := by
  apply change_power (b:=fun t => t) 3 tendsto_id (epoch_ratio M W)
  apply tail_zero (n:=3) (Y:=fun t => deriv J t-deriv (trial M W C Z Y) t) (by decide)
  · have hv := (hj.sub_const U).sub (trial_limit M W C ha.boundZ ha.boundY)
    simpa only [sub_self] using hv
  · filter_upwards [hs,trial_smooth ha] with t ht hv
    exact (ht.hasDerivAt.sub_const U).sub hv.hasDerivAt
  apply change_power (b:=epoch M W) 4 (epoch_top M W) (clock_ratio M W)
  have hh := he.sub (residual ha)
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards with t
  rw [smul_sub,smul_smul,←pow_succ',smul_sub]
  abel

lemma trial_scale (hu : 0 < epoch M W t) (j W₀ C : E) (Z Y : ℝ → E) :
    (epoch M W t)^3 • (j-W₀-trial M W C Z Y t) + (epoch M W t)⁻¹ • Y t =
      epoch M W t • ((epoch M W t)^2 • (j-W₀)-C)-Z t := by
  unfold trial
  generalize epoch M W t = u at *
  rw [smul_sub,smul_add,smul_add,smul_smul,smul_inv_smul₀ (pow_pos hu 3).ne',
    smul_smul (u^3),show u^3*(u^2)⁻¹=u by field_simp,
    show u^3*(u^4)⁻¹=u⁻¹ by field_simp]
  module

theorem integrated (ha : Adjusted (shift M W) C P₀ P₁ Z Y)
    (hj : Tendsto J atTop (𝓝 U)) (hs : ∀ᶠ t in atTop, DifferentiableAt ℝ J t)
    (he : Tendsto (fun t => epoch M W t •
      ((epoch M W t)^3 • deriv J t-P₀ t)-P₁ t) atTop (𝓝 0)) :
    Second M W U C J Z := by
  refine ⟨ha.boundZ,?_⟩
  have hi : Tendsto (fun t => (epoch M W t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (epoch_top M W)
  have hd := (residual_limit ha hj hs he).add (vanish hi ha.boundY)
  rw [add_zero] at hd
  apply hd.congr'
  filter_upwards [(epoch_top M W).eventually (eventually_gt_atTop (0:ℝ))] with t ht
  exact trial_scale ht (J t) U C Z Y

end Tidal.LongRange

end ThreeBody.Space
