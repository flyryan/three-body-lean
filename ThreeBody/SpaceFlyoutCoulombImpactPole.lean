module

public import ThreeBody.SpaceFlyoutCoulombImpactSeven

/-! # The colliding direction is stationary at impact -/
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
def rayAt (f : ℝ → Triple3) (t : ℝ) := (lengthAt f t)⁻¹ • pair (f t)

def tangent (f : ℝ → Triple3) (t : ℝ) :=
  (lengthAt f t/pairing f t) • pair (deriv f t) - rayAt f t

def twist (f : ℝ → Triple3) (t : ℝ) :=
  (pairing f t/lengthAt f t^2) • tangent f t

lemma ray_norm (ht : 0 < lengthAt f t) : ‖rayAt f t‖=1 := by
  rw [rayAt,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  exact inv_mul_cancel₀ ht.ne'

lemma twist_sq (ht : 0 < lengthAt f t) (hu : pairing f t ≠ 0) (M : Masses) :
    ‖twist f t‖^2 =
      (2*specific M (f t) (deriv f t)-massTerm (gm M) (lengthAt f) (pairing f) t)/lengthAt f t^2 := by
  have hh : ⟪pair (deriv f t),rayAt f t⟫=(lengthAt f t)⁻¹ * pairing f t := by
    rw [rayAt,real_inner_smul_right,real_inner_comm (pair (f t))]
    rfl
  rw [twist,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,tangent,norm_sub_sq_real,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,hh,ray_norm ht,
    specific,massTerm,show ‖pair (f t)‖=lengthAt f t from rfl]
  field_simp
  ring

theorem Sight.stationary (j : Sight M e D f τ d) :
    Tendsto (twist f) (𝓝[≠] τ) (𝓝 0) := by
  have h := (j.work.const_mul 2).sub (j.arc.mass_tide j.quadratic)
  rw [mul_div_cancel₀ _ two_ne_zero,sub_self] at h
  have he : Tendsto (fun t => ‖twist f t‖^2) (𝓝[≠] τ) (𝓝 0) := by
    apply h.congr'
    filter_upwards [j.vicinity,j.arc.moving] with t ht hu
    rw [twist_sq ht.2.2.2 hu M,←RadialPhase.instant_eq ht.2.1 ht.2.2.1]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [sub_zero,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using he.sqrt

lemma Sight.tangent_small (j : Sight M e D f τ d) :
    Tendsto (fun t => (lengthAt f t)⁻¹ • tangent f t) (𝓝[≠] τ) (𝓝 0) := by
  have h := j.inverse_pairing.smul j.stationary
  rw [zero_smul] at h
  apply h.congr'
  filter_upwards [j.arc.gap,j.arc.moving] with t ht hu
  rw [twist,smul_smul]
  congr 1
  field_simp

end Impact

end Tidal.LongRange

end ThreeBody.Space
