module

public import ThreeBody.SpaceFlyoutCoulombImpactStretch

/-! # Normalized incoming and outgoing velocities in the common impact direction -/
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
namespace Sight
variable (j : Sight M e D f τ d)
include j

lemma velocity_size :
    Tendsto (fun t => lengthAt f t*‖pair (deriv f t)‖^2) (𝓝[≠] τ) (𝓝 (2*gm M)) := by
  have hu := j.length_zero.mul (j.energy.tendsto.mono_left nhdsWithin_le_nhds)
  have hz := (hu.const_mul 2).const_add (2*gm M)
  rw [zero_mul,mul_zero,add_zero] at hz
  apply hz.congr'
  filter_upwards [j.vicinity] with t ht
  rw [RadialPhase.instant_eq ht.2.1 ht.2.2.1,specific]
  have hp : 0 < ‖pair (f t)‖ := ht.2.2.2
  unfold lengthAt innerRadius
  field_simp
  ring

lemma projected_size :
    Tendsto (fun t => pairing f t^2/lengthAt f t) (𝓝[≠] τ) (𝓝 (2*gm M)) := by
  have hg := (j.arc.mass_limit.mul j.length_zero).const_add (2*gm M)
  rw [mul_zero,add_zero] at hg
  apply hg.congr'
  filter_upwards [j.arc.gap,j.arc.mass_identity] with t ht he
  rw [he]
  field_simp

lemma inverse_pairing :
    Tendsto (fun t => lengthAt f t/pairing f t) (𝓝[≠] τ) (𝓝 0) := by
  have hp := mul_pos two_pos (gm_pos M)
  have hh := j.arc.pairing_limit.div j.projected_size hp.ne'
  rw [zero_div] at hh
  apply hh.congr'
  filter_upwards [j.arc.moving,j.arc.gap] with t ht hg
  simp only [Pi.div_apply]
  field_simp

lemma normalized_velocity :
    Tendsto (fun t => ‖(lengthAt f t/pairing f t) • pair (deriv f t)‖^2)
      (𝓝[≠] τ) (𝓝 1) := by
  have hp := mul_pos two_pos (gm_pos M)
  have hh := j.velocity_size.div j.projected_size hp.ne'
  rw [div_self hp.ne'] at hh
  apply hh.congr'
  filter_upwards [j.arc.moving,j.arc.gap] with t ht hg
  simp only [Pi.div_apply]
  rw [norm_smul,Real.norm_eq_abs,mul_pow, sq_abs]
  field_simp

theorem velocity :
    Tendsto (fun t => (lengthAt f t/pairing f t) • pair (deriv f t))
      (𝓝[≠] τ) (𝓝 d) := by
  let Z := fun t => (lengthAt f t/pairing f t) • pair (deriv f t) -
    (lengthAt f t)⁻¹ • pair (f t)
  have hz : Tendsto (fun t => ‖Z t‖^2) (𝓝[≠] τ) (𝓝 0) := by
    have h := (j.normalized_velocity.sub_const 2).add (j.ray.norm.pow 2)
    rw [j.unit,show (1:ℝ)-2+1^2=0 by norm_num] at h
    apply h.congr'
    filter_upwards [j.arc.gap,j.arc.moving] with t ht hu
    unfold Z
    rw [norm_sub_sq_real,real_inner_smul_left,
      real_inner_smul_right,real_inner_comm (pair (f t))]
    change _ = _ - 2 * (lengthAt f t / pairing f t *
      ((lengthAt f t)⁻¹ * pairing f t)) + _
    rw [show lengthAt f t / pairing f t * ((lengthAt f t)⁻¹ * pairing f t)=1 by
      field_simp,mul_one]
  have hj : Tendsto Z (𝓝[≠] τ) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [sub_zero,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hz.sqrt
  simpa only [Z,sub_add_cancel,zero_add] using hj.add j.ray

end Sight

end Impact

end Tidal.LongRange

end ThreeBody.Space
