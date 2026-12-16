module

public import ThreeBody.SpaceFlyoutCoulombImpactTiltAgreement

/-! # Common gravity and normalization of the exterior inertia -/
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
/-- Choose the spectator radius so the outer inertia is one, with the
same prescribed gravitational constant for both explanations. -/
structure Units (M : Masses) (R H b c : ℝ) : Prop where
  radius : 0<R
  weight : outerMass M*R^2=1
  full : M.G*M.total/R^3=g₀
  single : M.G*M.m₁/R^3=H
  fst : left M=b
  snd : right M=c

lemma scale_exists {G H : ℝ} (hG : 0<G) (hH : 0<H) (hu : H<g₀) :
    ∃ R : ℝ, 0<R ∧ R^5=G*g₀/(H*(g₀-H)) := by
  have hg : 0<g₀ := hH.trans hu
  have ht : 0<G*g₀/(H*(g₀-H)) := by have := sub_pos.mpr hu; positivity
  exact ⟨(G*g₀/(H*(g₀-H)))^((5:ℝ)⁻¹),Real.rpow_pos_of_pos ht _,
    Real.rpow_inv_natCast_pow ht.le (by decide : (5:ℕ)≠0)⟩

theorem build {G H : ℝ} (hG : 0<G) (hH : 0<H) (hu : H<g₀)
    (hb : 0<b) (hc : 0<c) (hbc : b+c=1) :
    ∃ (M : Masses) (R : ℝ), M.G=G ∧ Units M R H b c := by
  obtain ⟨R,hR,h₅⟩ := scale_exists hG hH hu
  let t := R^3/G
  have ht : 0<t := by unfold t; positivity
  have hd : 0<g₀-H := sub_pos.mpr hu
  have hg : 0<g₀ := hH.trans hu
  let M : Masses := ⟨H*t,b*((g₀-H)*t),c*((g₀-H)*t),G,
      mul_pos hH ht,mul_pos hb (mul_pos hd ht),mul_pos hc (mul_pos hd ht),hG⟩
  have hp : M.m₂+M.m₃=(g₀-H)*t := by
    change b*_+c*_=_
    rw [←add_mul,hbc,one_mul]
  have hm : M.total=g₀*t := by
    rw [Masses.total,add_assoc,hp]
    change H*t+_=_
    ring
  refine ⟨M,R,rfl,hR,?_,?_,?_,?_,?_⟩
  · rw [outerMass,hp,hm]
    change H*t*((g₀-H)*t)/(g₀*t)*R^2=1
    unfold t
    field_simp
    field_simp at h₅
    linarith only [h₅]
  · rw [hm]
    change G*(g₀*t)/R^3=g₀
    unfold t
    field_simp
  · change G*(H*t)/R^3=H
    unfold t
    field_simp
  · rw [left,hp]
    exact mul_div_cancel_right₀ _ (mul_pos hd ht).ne'
  · rw [right,hp]
    exact mul_div_cancel_right₀ _ (mul_pos hd ht).ne'

end Tilted

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
