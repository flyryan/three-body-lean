module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownRebuild

/-! # Gravity and angle constraints of the reflected charts -/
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
namespace Resolution

namespace Reflected

lemma gravitation {a u v w r g h : ℝ} (ha : 0<a) (hh : 0<h)
    (hp : h*(216*u*v)=5*a^3) (hk : 4*(w^2+4*r)^3=81*(g-h)^2) :
    2304*u^2*(4*((w^2+r)*v^2/a^2)-3*(w*v/a)^2)^3=25*(v^2)^2*(g/h-1)^2 := by
  have h₀ : 4*((w^2+r)*v^2/a^2)-3*(w*v/a)^2=(w^2+4*r)*v^2/a^2 := by
    field_simp
    ring
  rw [h₀]
  apply mul_left_cancel₀ (show (a^6*h^2)≠0 by positivity)
  calc
    _ = (h*(216*u*v))^2*v^4*(4*(w^2+4*r)^3)/81 := by field_simp; ring
    _ = _ := by rw [hk,hp]; field_simp; ring

variable {i j : Data} (z₀ : Reflected i j)
include z₀

lemma gravity : 2304*(encode i j).sqU*(4*(encode i j).K-3*(encode i j).m^2)^3=
    25*(encode i j).sqV^2*((encode i j).G-1)^2 := by
  have he : i.h*(216*meanZ i j*halfZ i j)=5*i.a^3 := by
    unfold meanZ halfZ
    linear_combination 54*z₀.gap
  exact gravitation z₀.sign z₀.first.single he z₀.first.gravity

lemma third_order : (encode i j).m^2 < (encode i j).K := by
  have ha := z₀.sign
  have hv := z₀.vne
  change (i.w*halfZ i j/i.a)^2<(i.w^2+i.r)*(halfZ i j)^2/i.a^2
  rw [div_pow,mul_pow]
  exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos ha)).mpr
    (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ z₀.first.mix) (sq_pos_of_ne_zero hv))

lemma moving : 0≤(encode i j).L := by
  have h₀ : 0 ≤ i.V := (sq_nonneg _).trans z₀.first.speed
  have h₁ : 0≤j.V := (sq_nonneg _).trans z₀.second.speed
  exact mul_nonneg (by positivity : 0≤(i.V+j.V)/2) (div_pos z₀.product (pow_pos z₀.sign 3)).le

theorem valid : (encode i j).Valid :=
  ⟨z₀.first.size,z₀.sign,z₀.product,z₀.third_order,(one_lt_div z₀.first.single).mpr z₀.first.apart,
    z₀.moving,z₀.sum,z₀.angular,z₀.gravity⟩

end Reflected

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
