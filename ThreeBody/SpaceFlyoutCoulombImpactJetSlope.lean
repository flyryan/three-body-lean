module

public import ThreeBody.SpaceFlyoutCoulombImpactJetPolynomial

/-! # The leading slope of the polynomial at a contact -/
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
namespace Compare
variable {A B : Imprint} {r₁ r₂ v₁ v₂ : ℝ}
def quotient (x y : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => x^n+y*quotient x y n

lemma quotient_eq (x y : ℝ) (n : ℕ) :
    (x-y)*quotient x y n=x^n-y^n := by
  induction n with
  | zero => simp [quotient]
  | succ n ih =>
    rw [quotient,pow_succ,pow_succ]
    linear_combination y*ih

lemma quotient_limit (h : Tendsto p (𝓝[≠] 0) (𝓝 a)) (k : Tendsto q (𝓝[≠] 0) (𝓝 a))
    (n : ℕ) : Tendsto (fun u => quotient (p u) (q u) (n+1))
      (𝓝[≠] 0) (𝓝 ((n+1:ℝ)*a^n)) := by
  induction n with
  | zero => simp [quotient]
  | succ n ih =>
    change Tendsto (fun u => p u^(n+1)+q u*quotient (p u) (q u) (n+1)) _ _
    convert! (h.pow (n+1)).add (k.mul ih) using 2
    push_cast
    ring

def slope (A : Imprint) (u x y : ℝ) :=
  quotient x y 7/A.residue - quotient x y 4 - A.even*u^4*(x+y) - A.stretch*u^6

lemma slope_limit (h : Tendsto p (𝓝[≠] 0) (𝓝 a)) (k : Tendsto q (𝓝[≠] 0) (𝓝 a))
    (ha : a≠0) (he : a^3=A.residue) :
    Tendsto (fun u => slope A u (p u) (q u)) (𝓝[≠] 0) (𝓝 (3*a^3)) := by
  have hu : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := ((((quotient_limit h k 6).div_const A.residue).sub (quotient_limit h k 3)).sub
    (((hu.pow 4).const_mul A.even).mul (h.add k))).sub ((hu.pow 6).const_mul A.stretch)
  convert! hl using 2
  rw [←he]
  norm_num
  field_simp
  ring

lemma slope_equation (he : A.residue=B.residue) (r b u x y : ℝ) :
    (x-y)*slope A u x y =
      (A.even-B.even)*u^4*y^2+(A.stretch-B.stretch)*u^6*y+
        (r-b)*u^8+(residual A r u x-residual B b u y) := by
  rw [slope]
  simp only [residual,←he]
  linear_combination A.residue⁻¹ * quotient_eq x y 7 - quotient_eq x y 4

end Compare

end Impact

end Tidal.LongRange

end ThreeBody.Space
