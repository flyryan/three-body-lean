module

public import ThreeBody.SpaceFlyoutCoulombImpactDriftBound

/-! # A physical-time angular observable through the order of the work rate -/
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

lemma oblique (a : ℝ) : Gentle τ (lengthAt f)
    (fun t => ⟪rayAt f t,bent M f a t⟫) ⟪d,bend (-jacobi M f τ) d 0⟫ := by
  have hx := (Ejection.spectator_diff j.law j.separate).hasDerivAt.neg
  have hp : 0 < ‖-jacobi M f τ‖ := by rw [norm_neg];exact j.radius_pos
  have hz := Gentle.from_derivative j.arc.scales (hx.inner ℝ j.direction_rate)
  rw [direction_here] at hz
  have hh : Gentle τ (lengthAt f) (fun t => ⟪-jacobi M f t,rayAt f t⟫)
      ⟪-jacobi M f τ,d⟫ := by
    apply hz.eq
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [direction,ite_eq_right (show t≠τ from ht)]
    rfl
  apply gentle_bend j.arc.scales hh (Gentle.from_derivative j.arc.scales (Burrau.radial_rate hp hx))
    (j.arc.gap.mono fun _ ht => ray_norm ht) hp (hx.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) j.ray j.unit a

lemma skew_gentle : Gentle τ (lengthAt f) (fun t => ⟪rayAt f t,excess M f t⟫)
    (3*octupole M (jacobi M f τ) d) := by
  have hh := (Gentle.fixed τ (lengthAt f) (M.G*M.m₁)).mul
    (((Gentle.fixed τ (lengthAt f) ((Flyout.right M)^2)).mul (j.oblique (-Flyout.right M))).sub
      ((Gentle.fixed τ (lengthAt f) ((Flyout.left M)^2)).mul (j.oblique (Flyout.left M))))
  simp only [excess,real_inner_smul_right,inner_sub_right]
  rw [tendsto_nhds_unique j.skew (show Tendsto (fun t => ⟪rayAt f t,excess M f t⟫)
    (𝓝[≠] τ) _ by simp only [excess,real_inner_smul_right,inner_sub_right];exact hh.value)]
  exact hh

lemma tidal_variation :
    Tendsto (fun t => (⟪rayAt f t,Bounds.field M (f t)⟫/lengthAt f t -
      tide M (jacobi M f τ) d - 3*octupole M (jacobi M f τ) d*lengthAt f t)/(t-τ))
      (𝓝[≠] τ) (𝓝 (tideRate M (jacobi M f τ) (deriv (jacobi M f) τ) d)) := by
  have h := j.tide_slope.add j.skew_gentle.flat
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [j.inner_pull,j.arc.gap,self_mem_nhdsWithin] with t ht hv hu
  have h₀ := sub_ne_zero.mpr (show t≠τ from hu)
  simp only [ht,inner_add_right,tidal,tide,real_inner_smul_right]
  field_simp
  ring

end Sight

end Impact

end Tidal.LongRange

end ThreeBody.Space
