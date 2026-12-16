module

public import ThreeBody.SpaceFlyoutCoulombImpactRays

/-! # Forces and kinetic power as two measurements of the same arms -/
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
namespace Multipole

lemma pull_projection (M : Masses) (f : ℝ → Triple3) (t k : ℝ)
    (ht : 0 < lengthAt f t) (y : E) :
    ⟪y,pull (k • pair (f t)-jacobi M f t)⟫ =
      (k*lengthAt f t*⟪y,rayAt f t⟫-⟪y,jacobi M f t⟫)/(armLength M f t k)^3 := by
  rw [pull,real_inner_smul_right,inner_sub_right,real_inner_smul_right,
    length_projection ht,armLength]
  ring

lemma arm_rate (M : Masses) (f : ℝ → Triple3) (t k : ℝ)
    (ht : 0 < lengthAt f t) :
    -k*⟪pair (f t),pull (k • pair (f t)-jacobi M f t)⟫ =
      k*lengthAt f t*(aim M f t-k*lengthAt f t)/(armLength M f t k)^3 := by
  rw [pull,real_inner_smul_right,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm (jacobi M f t) (pair (f t)),
    length_projection ht,aim,armLength,show ‖pair (f t)‖=lengthAt f t from rfl]
  ring

lemma effect_split (M : Masses) (ht : 0 < lengthAt f t) :
    tidePart M f t = blend M (fun k => k*lengthAt f t*(aim M f t-k*lengthAt f t)/
        (armLength M f t k)^3) := by
  rw [blend,←arm_rate M f t _ ht,←arm_rate M f t _ ht,first_arm,second_arm,tidePart,
    Detection.effect,Bounds.field,real_inner_smul_right,inner_sub_right]
  linear_combination
    -M.G*M.m₁*⟪pair (f t),pull ((f t).2.1-(f t).1)⟫*reduced1 M+
    M.G*M.m₁*⟪pair (f t),pull ((f t).2.2-(f t).1)⟫*reduced2 M

lemma kinetic_split (M : Masses) (ht : 0 < lengthAt f t) :
    applied M f t=blend M (fun k => (k*lengthAt f t*along M f t-swell M f t)/
      (armLength M f t k)^3) := by
  rw [applied,force,Flyout.offset_accel,real_inner_smul_right,←mul_assoc,
    ←show outerMass M*Detection.gravity M=outerMass M*(M.G*M.total) from rfl,
    ←polarity,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    blend,along,swell,real_inner_comm (deriv (jacobi M f) t) (jacobi M f t),
    ←pull_projection M f t _ ht,←pull_projection M f t _ ht,first_arm,second_arm,A0]
  linear_combination
    M.G*M.m₁*⟪deriv (jacobi M f) t,pull ((f t).2.1-(f t).1)⟫*Flyout.left_mul M+
    M.G*M.m₁*⟪deriv (jacobi M f) t,pull ((f t).2.2-(f t).1)⟫*Flyout.right_mul M

end Multipole

end Impact

end Tidal.LongRange

end ThreeBody.Space
