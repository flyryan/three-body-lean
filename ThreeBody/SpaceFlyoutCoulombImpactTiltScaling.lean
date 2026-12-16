module

public import ThreeBody.SpaceFlyoutCoulombImpactTiltUnits

/-! # Mass labels, cusp and exterior marker of a scaled encounter -/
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
namespace Units
variable {R H k : ℝ} (u₀ : Units M R H b c)
include u₀

lemma pair_gravity : gm M/R^3=g₀-H := by
  rw [←u₀.full,←u₀.single,gm,Masses.total]
  ring

lemma second_mass : M.G*M.m₂/R^3=b*(g₀-H) := by
  rw [←u₀.pair_gravity,←u₀.fst,left,gm]
  have := add_pos M.h₂ M.h₃
  have := u₀.radius
  field_simp

lemma third_mass : M.G*M.m₃/R^3=c*(g₀-H) := by
  rw [←u₀.pair_gravity,←u₀.snd,right,gm]
  have := add_pos M.h₂ M.h₃
  have := u₀.radius
  field_simp

lemma cube (hk : k^3=9*(g₀-H)/2) : (k*R)^3=9*gm M/2 := by
  rw [mul_pow,hk,←u₀.pair_gravity]
  have := u₀.radius
  field_simp

lemma cusp (hp : 0<k) (he : g₀*(b*c*k^2)=Λ*H) :
    innerMass M*(k*R)^2=Λ := by
  have hr := u₀.radius
  have hu := mul_pos hp hr
  have h := actual_balance M hu hr
  rw [Balanced,u₀.weight,one_mul,pressure_eq _ hu hr,u₀.single,Constants.mix] at h
  simp only [constants,u₀.full,u₀.fst,u₀.snd,mul_div_cancel_right₀ _ hr.ne'] at h
  have hH : 0<H := by
    rw [←u₀.single]
    exact div_pos (mul_pos M.grav M.h₁) (pow_pos hr _)
  exact mul_right_cancel₀ hH.ne' (h.symm.trans he)

lemma marker : Inertia.marker M=g₀^2 := by
  rw [large_eq,polarity]
  change outerMass M*(outerMass M*(M.G*M.total))^2=_
  rw [←u₀.full]
  have hr := u₀.radius
  have hw : outerMass M=1/R^2 := (eq_div_iff (pow_pos hr _).ne').mpr u₀.weight
  rw [hw]
  field_simp

lemma transports (x y : ℝ)
    (hx : M.G*x/R^3 < M.G*y/R^3) : x < y := by
  exact lt_of_mul_lt_mul_left
    ((div_lt_div_iff_of_pos_right (pow_pos u₀.radius _)).mp hx) M.grav.le

lemma sorted (h₁ : c*(g₀-H)<H) (h₂ : H<b*(g₀-H)) :
    M.m₃<M.m₁ ∧ M.m₁<M.m₂ := by
  constructor
  · apply u₀.transports; rwa [u₀.single,u₀.third_mass]
  · apply u₀.transports; rwa [u₀.single,u₀.second_mass]

end Units

end Tilted

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
