module

public import ThreeBody.SpaceFlyoutCoulombImpactPoint
public import ThreeBody.SpaceFlyoutCoulombImpactCombine

/-! # Two physical force arms and their common scaling -/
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

def armLength (M : Masses) (f : ℝ → Triple3) (t k : ℝ) :=
  ‖k • pair (f t)-jacobi M f t‖

lemma first_arm (M : Masses) (f : ℝ → Triple3) (t : ℝ) :
    (-(right M)) • pair (f t)-jacobi M f t=(f t).2.1-(f t).1 := by
  rw [jacobi,Flyout.offset]
  module

lemma second_arm (M : Masses) (f : ℝ → Triple3) (t : ℝ) :
    left M • pair (f t)-jacobi M f t=(f t).2.2-(f t).1 := by
  rw [jacobi,Flyout.offset,
    show left M=1-right M from eq_sub_of_add_eq (Flyout.split M),pair]
  module

lemma scaled_norm {p : E} (y : E) (k : ℝ) (hp : 0 < ‖p‖) (hy : 0 < ‖y‖) :
    (‖k • p-y‖/‖y‖)^2 = scaleSq ⟪y,‖p‖⁻¹ • p⟫ (‖y‖^2) (k/‖y‖^2*‖p‖) := by
  rw [div_pow,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm y p,scaleSq]
  field_simp
  ring

lemma polarity (M : Masses) : A0 M=outerMass M*Detection.gravity M := by
  have ht := M.total_pos
  rw [outerMass,A0,Detection.gravity]
  field_simp

lemma field_split (M : Masses) (f : ℝ → Triple3) (t : ℝ) :
    fieldPart M f t=blend M (fun k => (armLength M f t k)⁻¹) := by
  rw [fieldPart,exterior,←polarity M,RadialPhase.outside,blend,armLength,armLength,
    first_arm,second_arm,A0]
  have h₁ := Flyout.left_mul M
  have h₂ := Flyout.right_mul M
  linear_combination M.G*M.m₁/‖(f t).2.1-(f t).1‖*h₁ + M.G*M.m₁/‖(f t).2.2-(f t).1‖*h₂

lemma length_projection (ht : 0 < lengthAt f t) (y : E) :
    ⟪y,pair (f t)⟫ = lengthAt f t*⟪y,rayAt f t⟫ := by
  rw [rayAt,real_inner_smul_right,mul_inv_cancel_left₀ ht.ne']

end Multipole

end Impact

end Tidal.LongRange

end ThreeBody.Space
