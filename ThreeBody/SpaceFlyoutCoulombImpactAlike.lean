module

public import ThreeBody.SpaceFlyoutCoulombImpactLocalMoments

/-! # Algebra of the already identified angle data -/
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
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole


namespace Twin
variable (l : Twin M e D f d D' f' w τ)
include l

lemma swell_aligned : swell M f τ=swell M f' τ := l.gram.xy

lemma angle_sq : ⟪jacobi M f τ,d⟫^2=⟪jacobi M f' τ,w⟫^2 :=
  l.same.eight.seven.projection_sq l.j l.k

lemma antenna :
    ⟪jacobi M f τ,d⟫*⟪deriv (jacobi M f) τ,d⟫=
      ⟪jacobi M f' τ,w⟫*⟪deriv (jacobi M f') τ,w⟫ := l.same.product l.j l.k

lemma radial_bend :
    ⟪jacobi M f τ,d⟫*deflection M (jacobi M f τ) d =
    ⟪jacobi M f' τ,w⟫*deflection M (jacobi M f' τ) w := by
  have he : ∀ x d, ⟪x,d⟫*deflection M x d =
      (-Detection.gravity M*⟪x,d⟫^2/‖x‖^3 +
        3/7*(3*M.G*M.m₁*⟪x,d⟫^2/‖x‖^5)*(‖x‖^2-⟪x,d⟫^2))/2 := by
    intros
    rw [deflection,glint,tug]
    ring
  rw [he,he,l.angle_sq,l.gram.nx]

lemma outer_accel :
    (‖deriv (jacobi M f) τ‖^2+⟪jacobi M f τ,force M f τ⟫) =
    (‖deriv (jacobi M f') τ‖^2+⟪jacobi M f' τ,force M f' τ⟫) := by
  rw [l.j.force_at,l.k.force_at,pull,pull]
  simp only [real_inner_smul_right,norm_neg,inner_neg_right,real_inner_self_eq_norm_sq,
    l.gram.nx,l.gram.ny]

lemma cubic_value :
    A3 M*L3 ⟪jacobi M f τ,d⟫ (reach M f τ^2) =
    A3 M*L3 ⟪jacobi M f' τ,w⟫ (reach M f' τ^2) := by
  rcases eq_or_ne M.m₂ M.m₃ with he|he
  · simp only [A3,left,right,he,sub_self,mul_zero,zero_mul]
  have hh := odd_injective he (l.same.eight.fixed l.j l.k)
  rw [odd_factor l.j.radius_pos,odd_factor l.k.radius_pos,l.gram.nx] at hh
  have hp := l.k.radius_pos
  have hr : L3 ⟪jacobi M f τ,d⟫ (reach M f τ^2) =
      L3 ⟪jacobi M f' τ,w⟫ (reach M f' τ^2) := by
    rw [reach,reach,l.gram.nx,L3,L3]
    field_simp at hh
    linear_combination hh/2
  rw [hr]

lemma fourth_value :
    L4 ⟪jacobi M f τ,d⟫ (reach M f τ^2) = L4 ⟪jacobi M f' τ,w⟫ (reach M f' τ^2) := by
  have hh := congrArg (fun z : ℝ => z^2) l.angle_sq
  simp only [←pow_mul] at hh
  rw [L4,L4,l.reach_aligned,l.angle_sq,show ⟪jacobi M f τ,d⟫^4=⟪jacobi M f' τ,w⟫^4 from hh]

end Twin

end Impact

end Tidal.LongRange

end ThreeBody.Space
