module

public import ThreeBody.SpaceFlyoutCoulombImpactRowRates

/-! # Inertia coefficient at a common intrinsic scale -/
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
lemma scaled_length (hα : α^3=1/signature M) : (α*binding M)^3=9*gm M/2 := by
  have hp := gm_pos M
  have hb := binding_pos M
  rw [mul_pow,hα,signature,firstCoeff]
  field_simp

lemma scaled_energy (M : Masses) (e τ : ℝ) (f : ℝ → Triple3) (hα : 0<α) :
    9*instant M e f τ/(5*(α*binding M)^2)=9*internal M e f τ/(5*(coreWeight M*α^2)) := by
  have hp := inner_pos M
  have hb := binding_pos M
  rw [internal,coreWeight]
  field_simp

lemma rearrange (Λ z p y a h w r : ℝ) :
    response Λ z p y a h w r=
      3/9163*a^2*Λ*(h*shift₂ z p y)+150/1309*a*(Λ*h*w*shift₃ z p y)+
      27/374*(Λ*h*(w^2+r)*shift₄ z p y) := by
  unfold response
  ring

theorem row17_scaled (j : Sight M e D f τ d) (hα : 0<α) (h₃ : α^3=1/signature M)
    (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q) :
    term (chart (inertiaAt M f) τ) 17 =
      3/9163*(9*internal M e f τ/(5*(coreWeight M*α^2)))^2*(coreWeight M*α^2)*
        (tideRate M (jacobi M f τ) (deriv (jacobi M f) τ) d/2)+
      150/1309*(9*internal M e f τ/(5*(coreWeight M*α^2)))*
        (α^3*(skewChange M f τ d-7*(coreWeight M*(binding M*octupole M (jacobi M f τ) d))*
          (swell M f τ/reach M f τ^2)))+
      27/374*(α^4*quarticRate M (jacobi M f τ) (deriv (jacobi M f) τ) d) := by
  obtain ⟨_,_,l⟩ := normalized j (scaled_length h₃) H ho
  have hs := third_scale M f τ α d j.radius_pos
  simp only [swell,reach] at hs
  rw [l.seventeenth,rearrange,second_scale _ _ _ j.radius_pos,hs,fourth_scale,
    scaled_energy _ _ _ _ hα,show innerMass M*(α*binding M)^2=coreWeight M*α^2 by
      unfold coreWeight; ring]
  rfl

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
