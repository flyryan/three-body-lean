module

public import ThreeBody.SpaceFlyoutCoulombRecoveredWave

/-! # A common late scale for parabolic and hyperbolic ejection -/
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
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace BinaryEnd
open Detection (rho innerRadius outerRadius positive_gravity)
open Scattering (Tracks Decay limited fixed integrate)
open RadialPhase (instant pairing lenz central)
variable {P₁ Z₁ : Triple3} {k l δ ε η h₀ ω θ₀ : ℝ} {p q p₀ q₀ α β : ℝ → ℝ}
  {R S J₁ F G F₁ G₁ : ℝ → E}
/-- The pair is bounded. The outer body has enough growth to give an
integrable tide even with zero final speed. No lower pair clearance is used. -/
structure Ray (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) (W : E)
    : Prop extends Echo.Apart M e D f W where
  bound : 2*e < Echo.leading M W
  generous : ∃ b > 0, ∀ᶠ t in atTop,
    t^2 ≤ b*rho M f t^3 ∧ t*‖deriv (jacobi M f) t‖ ≤ b*rho M f t

lemma outside (j : Echo.Apart M e D f W) : Tendsto (rho M f) atTop atTop := by
  obtain ⟨b,_,hb⟩ := j.small
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right atTop (-b) j.far)
  filter_upwards [hb] with t ht
  change innerRadius (f t) ≤ _ at ht
  change separation (f t) + -b ≤ outerRadius M (f t)
  linarith only [ht,(abs_le.mp (Ejection.near_pair M (f t))).2]

lemma scale_of_limits
    {u r : ℝ → ℝ} (hr : Tendsto r atTop atTop) (ha : 0 < a)
    (ht : Tendsto (fun t => r t^3/t^2) atTop (𝓝 a))
    (hv : Tendsto (fun t => √(r t)*u t) atTop (𝓝 b)) :
    ∃ c > 0, ∀ᶠ t in atTop, t^2 ≤ c*r t^3 ∧ t*u t ≤ c*r t := by
  have hc : 0 < 2/a := by positivity
  have hd : 0 < √(2/a) := by positivity
  refine ⟨max (2/a) (√(2/a)*(b+1)),hc.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hr.eventually (eventually_gt_atTop (0:ℝ)),eventually_gt_atTop (0:ℝ),
    ht.eventually (lt_mem_nhds (show a/2 < a by linarith)),
    hv.eventually (gt_mem_nhds (show b < b+1 by linarith))] with t h₁ h₂ h₃ h₄
  have hs : t^2 ≤ 2/a*r t^3 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith only [(lt_div_iff₀ (sq_pos_of_pos h₂)).mp h₃]
  refine ⟨hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),?_⟩
  have hl : t ≤ √(2/a)*r t*√(r t) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt h₁.le,Real.sq_sqrt hc.le]
    linarith only [hs]
  rcases le_total (u t) 0 with hn|hn
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos h₂.le hn)
      (mul_pos (hc.trans_le (le_max_left _ _)) h₁).le
  exact (mul_le_mul_of_nonneg_right hl hn).trans <| le_trans (by
    rw [mul_assoc (√(2/a)*r t),mul_right_comm (√(2/a)) (b+1)]
    exact mul_le_mul_of_nonneg_left h₄.le (by positivity))
      (mul_le_mul_of_nonneg_right (le_max_right (2/a) (√(2/a)*(b+1))) h₁.le)

theorem of_slow (H : Flight M e D f) (hd : Ici 0 ⊆ D)
    (hh : Inertia.SlowBinary M f) (he : e < 0) : Ray M e D f 0 := by
  obtain ⟨ht,d,_,_,hs⟩ := hh.2.2.2
  refine ⟨Echo.slow H hd hh,by simp [Echo.leading];linarith,?_⟩
  refine scale_of_limits hh.2.1 (mul_pos (by norm_num) (positive_gravity M)) ht (b:=‖√(2*Detection.gravity M) • d‖) ?_
  simpa only [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hs.norm

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
