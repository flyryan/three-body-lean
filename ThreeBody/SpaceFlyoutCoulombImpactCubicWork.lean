module

public import ThreeBody.SpaceFlyoutCoulombImpactTorqueWork

/-! # The cubic work and virial coefficients of a general impact -/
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
lemma Arc.cube_rate (j : Arc κ α τ ρ ν ψ) :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => ρ u^3) (3*ν t*ρ t) t := by
  filter_upwards [j.dr,j.gap] with t ht hp
  convert! ht.pow 3 using 1
  norm_num
  field_simp

namespace Sight
variable (j : Sight M e D f τ d)
include j

theorem cubic_work :
    Tendsto (fun t => (instant M e f t-instant M e f τ-
      tide M (jacobi M f τ) d/2*lengthAt f t^2)/lengthAt f t^3) (𝓝[≠] τ)
      (𝓝 (octupole M (jacobi M f τ) d)) := by
  let T := tide M (jacobi M f τ) d
  have he : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt
      (fun u => instant M e f u-instant M e f τ-T/2*lengthAt f u^2)
      (⟪pair (deriv f t),Bounds.field M (f t)⟫-T/2*(2*pairing f t)) t := by
    filter_upwards [j.vicinity,j.arc.square_rate] with t ht hs
    exact ((Shooting.Slow.energy_rate j.flight ht.1 ht.2.2.1).sub_const _).sub
      (hs.const_mul _)
  refine HasDerivAt.lhopital_zero_nhdsNE he j.arc.cube_rate ?_ ?_ ?_ ?_
  · filter_upwards [j.arc.gap,j.arc.moving] with t ht hv
    exact mul_ne_zero (mul_ne_zero (by norm_num) hv) ht.ne'
  · simpa using ((j.energy.tendsto.sub_const (instant M e f τ)).mono_left
      (nhdsWithin_le_nhds (s:={τ}ᶜ))).sub ((j.length_zero.pow 2).const_mul (T/2))
  · simpa using j.length_zero.pow 3
  have h := j.power_skew.div_const 3
  rw [mul_div_cancel_left₀ _ (by norm_num : (3:ℝ)≠0)] at h
  apply h.congr'
  filter_upwards [j.arc.gap,j.arc.moving] with t ht hv
  unfold T
  field_simp

theorem cubic_virial :
    Tendsto (fun t => (remainder M e f t-2*instant M e f τ-
      2*tide M (jacobi M f τ) d*lengthAt f t^2)/lengthAt f t^3) (𝓝[≠] τ)
      (𝓝 (5*octupole M (jacobi M f τ) d)) := by
  have h := (j.cubic_work.const_mul 2).add j.cubic_effect
  rw [←add_mul,show (2:ℝ)+3=5 by norm_num] at h
  apply h.congr'
  filter_upwards with t
  rw [remainder]
  ring

end Sight

end Impact

end Tidal.LongRange

end ThreeBody.Space
