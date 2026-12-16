module

public import ThreeBody.SpaceFlyoutCoulombImpactDetail
public import ThreeBody.SpaceFlyoutLinkImpulse

/-! # The local work of the tidal force vanishes at a binary contact -/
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
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
namespace Site
variable (j : Site M e D f τ)
include j

lemma local_field :
    ∃ K > 0, ∀ᶠ t in 𝓝 τ, ‖Bounds.field M (f t)‖ ≤ K*lengthAt f t := by
  let d := separation (f τ)/2
  have hd : 0 < d := div_pos j.separate two_pos
  have hc : ContinuousAt (fun t => separation (f t)) τ :=
    Ejection.separation_continuous.continuousAt.comp j.law.cont
  have hf := mul_pos M.grav M.h₁
  refine ⟨2*(M.G*M.m₁)/d^3,by positivity,?_⟩
  filter_upwards [hc.eventually (lt_mem_nhds (half_lt_self j.separate))] with t ht
  rw [div_mul_eq_mul_div]
  exact RadialPhase.field_estimate M hd ht.le

lemma work_zero :
    Tendsto (fun t => ⟪pair (deriv f t),Bounds.field M (f t)⟫) (𝓝 τ) (𝓝 0) := by
  obtain ⟨K,_,hK⟩ := j.local_field
  have hi := j.slow.const_mul K
  rw [mul_zero] at hi
  refine squeeze_zero_norm' ?_ hi
  filter_upwards [hK] with t ht
  rw [Real.norm_eq_abs,←mul_assoc,mul_comm (K*_)]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))

theorem energy_flat :
    Tendsto (fun t => (instant M e f t-instant M e f τ)/(t-τ)) (𝓝[≠] τ) (𝓝 0) := by
  have he : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => instant M e f u-instant M e f τ)
      ⟪pair (deriv f t),Bounds.field M (f t)⟫ t := by
    filter_upwards [j.vicinity] with t ht
    exact (Shooting.Slow.energy_rate j.flight ht.1 ht.2.2.1).sub_const _
  refine HasDerivAt.lhopital_zero_nhdsNE he
    (Eventually.of_forall fun t => (hasDerivAt_id' t).sub_const τ)
    (Eventually.of_forall fun _ => one_ne_zero) ?_ (nearby τ) ?_
  · simpa using (j.energy.tendsto.sub_const (instant M e f τ)).mono_left
      (nhdsWithin_le_nhds (s:={τ}ᶜ))
  simpa using j.work_zero.mono_left (nhdsWithin_le_nhds (s:={τ}ᶜ))

lemma effect_zero :
    Tendsto (fun t => Detection.effect M f t/(t-τ)) (𝓝[≠] τ) (𝓝 0) := by
  obtain ⟨K,_,hK⟩ := j.local_field
  have hi := j.arc.second_small.norm.const_mul K
  rw [norm_zero,mul_zero] at hi
  refine squeeze_zero_norm' ?_ hi
  filter_upwards [mem_nhdsWithin_of_mem_nhds hK] with t ht
  rw [norm_div,norm_div,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (lengthAt f t)),pow_two,mul_left_comm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))

lemma flat :
    Tendsto (fun t => (remainder M e f t-2*instant M e f τ)/(t-τ)) (𝓝[≠] τ) (𝓝 0) := by
  have he := (j.energy_flat.const_mul 2).add j.effect_zero
  rw [mul_zero,add_zero] at he
  apply he.congr'
  filter_upwards with t
  rw [Impact.remainder]
  ring

end Site

end Impact

end Tidal.LongRange

end ThreeBody.Space
