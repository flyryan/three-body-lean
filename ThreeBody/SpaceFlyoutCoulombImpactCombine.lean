module

public import ThreeBody.SpaceFlyoutCoulombImpactHarmonics

/-! # Cancellation of the dipole and the unequal-mass factors -/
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

def blend (M : Masses) (p : ℝ → ℝ) :=
  M.G*M.m₁*(M.m₂*p (-(right M))+M.m₃*p (left M))

lemma reduced1 (M : Masses) : M.m₂*right M=innerMass M := by
  rw [right,innerMass,mul_div_assoc]

lemma reduced2 (M : Masses) : M.m₃*left M=innerMass M := by
  rw [left,innerMass,mul_comm M.m₂ M.m₃,mul_div_assoc]

lemma raw (M : Masses) (a b c d u v : ℝ) :
    blend M (fun k => a+k*b+k^2*c+k^3*d+k^4*u+k^5*v) =
      A0 M*a+A2 M*((left M+right M)*c+(left M^2-right M^2)*d+
        (left M^3+right M^3)*u+(left M^4-right M^4)*v) := by
  rw [blend,A0,A2]
  linear_combination
    M.G*M.m₁*(-b+right M*c-right M^2*d+right M^3*u-right M^4*v)*reduced1 M+
    M.G*M.m₁*(b+left M*c+left M^2*d+left M^3*u+left M^4*v)*reduced2 M

lemma combine (M : Masses) (a b c d u v : ℝ) :
    blend M (fun k => a+k*b+k^2*c+k^3*d+k^4*u+k^5*v) =
      A0 M*a+A2 M*c+A3 M*d+A4 M*u+A5 M*v := by
  have h₂ : left M^2-right M^2=left M-right M := by
    rw [sq_sub_sq,Flyout.split,one_mul]
  have h₄ : left M^4-right M^4=(left M-right M)*(left M^2+right M^2) := by
    rw [←h₂]
    ring
  rw [raw,Flyout.split,h₄,h₂,A5,A4,A3]
  ring

lemma combine_powers (M : Masses) (a b c d : ℝ) :
    blend M (fun k => a+k*b+k^2*c+k^3*d) = A0 M*a+A2 M*c+A3 M*d := by
  simpa using combine M a b c d 0 0

lemma add_tail (M : Masses) (p q : ℝ → ℝ) (r : ℝ) :
    blend M (fun k => p k+r*q k) = blend M p + r*blend M q := by
  simp only [blend]
  ring

end Multipole

end Impact

end Tidal.LongRange

end ThreeBody.Space
