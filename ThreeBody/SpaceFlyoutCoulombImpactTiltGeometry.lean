module

public import ThreeBody.SpaceFlyoutCoulombImpactTiltSecond
public import ThreeBody.SpaceFlyoutCoulombImpactActual

/-! # The two states use the same nonzero angular momentum vector -/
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
namespace ContactSeries
namespace Tilted
/-- The outer direction, the outer velocity perpendicular to the
impact plane, and the common outgoing unit ray. -/
def point (R : ℝ) : E := !₂[R,0,0]
def velocity (R : ℝ) : E := !₂[0,0,R*√V₀]
def ray : E := !₂[z₀,√2*z₀,0]
def angular : E := !₂[0,-√V₀,0]

lemma length {R : ℝ} (h : 0<R) : ‖point R‖=R := by
  apply (sq_eq_sq₀ (norm_nonneg _) h.le).mp
  simp [norm3,point]

lemma squared_speed (R : ℝ) : ‖velocity R‖^2=R^2*V₀ := by
  simp [norm3,velocity,mul_pow,Real.sq_sqrt speed_pos.le]

lemma unit : ‖ray‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [norm3,ray,mul_pow,Real.sq_sqrt]
  linarith only [angle]

lemma direction (R : ℝ) : ⟪point R,ray⟫=R*z₀ := by simp [dot3,point,ray]
lemma transverse (R : ℝ) : ⟪velocity R,ray⟫=0 := by simp [dot3,velocity,ray]
lemma side (R : ℝ) : ⟪point R,velocity R⟫=0 := by simp [dot3,point,velocity]

lemma fixed_angular {R : ℝ} (w : outerMass M*R^2=1) :
    outerMass M • moment (point R) (velocity R)=angular := by
  ext i
  fin_cases i <;> simp [moment,point,velocity,angular]
  linear_combination (√V₀)*w

lemma angular_sq : ‖angular‖^2=V₀ := by
  simp [angular,norm3,Real.sq_sqrt speed_pos.le]

lemma angular_ne : angular ≠ 0 := by
  intro h
  have k := angular_sq
  rw [h,norm_zero,sq,zero_mul] at k
  exact speed_pos.ne' k.symm

end Tilted

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
