module

public import ThreeBody.SpaceFlyoutCoulombImpactRowPhysical

/-! # Resolving the unknown sign of the inner energy for equal partners -/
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
namespace PairEnergy
variable {I Λ p₀ z₁ z₂ V₁ V₂ g₀ w₀ r₀ : ℝ}

/-- The lower-order sign ambiguity would require two nearly transverse rays. -/
lemma near (hΛ : 0<Λ) (h₀ : 0<h) (hg : h≤g₀)
    (ha : 0<a)
    (h6 : I*(V₁-g₀)+Λ*a=I*(V₂-g₀)+Λ*(-a))
    (h10 : Λ*(-a^3/63+4*second h z₁/35)=Λ*(-(-a)^3/63+4*second h z₂/35))
    (h12 : I*g₀/12*(g₀-V₁+3*p₀^2)+
        Λ*(215*a^4/25872+a*second h z₁/11+5*0/66)=
      I*g₀/12*(g₀-V₂+3*p₀^2)+
        Λ*(215*(-a)^4/25872+(-a)*second h z₂/11+5*0/66)) :
    z₂^2 < z₁^2 ∧ 35*(z₁^2+z₂^2) < 30 ∧ 11*g₀ < 12*h := by
  have hd := mul_left_cancel₀ hΛ.ne' h10
  have hr : 11*g₀+6*(second h z₁+second h z₂)=0 := by
    apply mul_left_cancel₀ (mul_pos hΛ ha).ne'
    linear_combination 66*h12 + (11*g₀/2)*h6
  unfold second at hd hr
  refine ⟨?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ h₀.le
    linarith only [hd, pow_pos ha 3]
  · apply lt_of_mul_lt_mul_left _ h₀.le
    linarith only [hr,hg,h₀]
  · linarith only [hr, hd, pow_pos ha 3, mul_nonneg h₀.le (sq_nonneg z₂)]

lemma impossible (hΛ : 0<Λ) (h₀ : 0<h) (hg : h≤g₀) (hr : 0<r₀)
    (ha : 0<a)
    (h6 : I*(V₁-g₀)+Λ*a=I*(V₂-g₀)+Λ*(-a))
    (h10 : Λ*(-a^3/63+4*second h z₁/35)=Λ*(-(-a)^3/63+4*second h z₂/35))
    (h12 : I*g₀/12*(g₀-V₁+3*p₀^2)+
        Λ*(215*a^4/25872+a*second h z₁/11+5*0/66)=
      I*g₀/12*(g₀-V₂+3*p₀^2)+
        Λ*(215*(-a)^4/25872+(-a)*second h z₂/11+5*0/66))
    (h14 : 12*h≤11*g₀ ∨ Λ*(-1213*a^5/252252-2*a^2*second h z₁/637+90*a*0/1001+
        27*fourth h w₀ r₀ z₁/2002)=
      Λ*(-1213*(-a)^5/252252-2*(-a)^2*second h z₂/637+90*(-a)*0/1001+
        27*fourth h w₀ r₀ z₂/2002)) :
    False := by
  obtain ⟨hd,hs,hlt⟩ := near hΛ h₀ hg ha h6 h10 h12
  have h14 := h14.resolve_left hlt.not_ge
  have hK : fourth h w₀ r₀ z₁ < fourth h w₀ r₀ z₂ := by
    unfold fourth
    apply mul_lt_mul_of_pos_left _ (by positivity)
    linarith only [mul_pos (sub_pos.mpr hd) (sub_pos.mpr hs)]
  have hC : second h z₂ < second h z₁ := by
    unfold second
    apply mul_lt_mul_of_pos_left _ h₀
    linarith only [hd]
  have hm := mul_lt_mul_of_pos_left hC (pow_pos ha 2)
  linarith only [hK, hm, pow_pos ha 5, mul_left_cancel₀ hΛ.ne' h14]

end PairEnergy

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
