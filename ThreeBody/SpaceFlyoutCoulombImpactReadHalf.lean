module

public import ThreeBody.SpaceFlyoutCoulombImpactSeventh
public import ThreeBody.SpaceFlyoutCoulombImpactHalfDatum
public import ThreeBody.SpaceFlyoutCoulombImpactReadOct

/-! # The coefficient on the first odd scale after the octupole -/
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
namespace Arc
variable (j : Arc κ α τ ρ ν ψ)
include j


theorem read_rate (hm : 0 < μ)
    (hf : Half τ ρ ψ α 0 (2*γ) (5*χ) (11*v/7))
    (hd : Half τ ρ (fun t => q t-γ₀*(t-τ)) a 0 (μ*γ/(2*κ))
      (μ/κ*χ+ξ/(9*κ)) (μ/κ*(v/2)))
    (hp : p =ᶠ[𝓝[≠] τ] fun t => μ/ρ t+q t) :
    Tendsto (seventh τ (firstCoeff κ μ) (a-μ*α/(10*κ)) (30/7*(α/(10*κ))^2*μ^2) γ₀
      ((4*γ/(3*κ)-20/3*(α/(10*κ))^3)*μ^3) (excessCoeff κ μ (α/(10*κ)) γ χ ξ * μ^4) p)
        (𝓝[≠] τ) (𝓝 (45/7*firstCoeff κ μ*v)) := by
  have hk := j.mu
  let b := α/(10*κ)
  have he : α=10*κ*b := (mul_div_cancel₀ α (by positivity : 10*κ ≠ 0)).symm
  have hx : Half τ ρ (fun t => b+((q t-γ₀*(t-τ))-a)/μ) b 0 (γ/(2*κ))
      (χ/κ+ξ/(9*μ*κ)) (v/(2*κ)) := by
    have hg := hd.top.div_const μ
    rw [show μ/κ*(v/2)/μ=v/(2*κ) by field_simp] at hg
    refine ⟨j.scales,hg.congr' ?_⟩
    filter_upwards [j.gap] with t ht
    field_simp
    ring
  have hz := half_finish (half_product (j.weighted_normalized hf he) hx) hx
  rw [show ξ/(3*μ*κ)+64/33*b*(γ/κ)+30/11*(χ/κ)+57895/1617*b^4+
      (4*γ/(3*κ)-20/3*b^3)*b=excessCoeff κ μ b γ χ ξ by rw [excessCoeff];ring] at hz
  have hL : Tendsto (fun t => ρ t*(p t-γ₀*(t-τ)-(a-μ*α/(10*κ)))) (𝓝[≠] τ) (𝓝 μ) := by
    have hl := (j.length.mul (hd.cube.higher.expansion.value.sub_const (a-μ*α/(10*κ)))).const_add μ
    rw [zero_mul,add_zero] at hl
    apply hl.congr'
    filter_upwards [j.gap,hp] with t ht hu
    rw [hu]
    field_simp
    ring
  rw [show 45/7*firstCoeff κ μ*v=10*v/(7*κ)*μ^3 by rw [firstCoeff];ring]
  refine hz.observe hm hL (q := sixth τ (firstCoeff κ μ) (a-μ*α/(10*κ)) (30/7*b^2*μ^2) γ₀
    ((4*γ/(3*κ)-20/3*b^3)*μ^3) p) ?_
  filter_upwards [j.gap,hp] with t ht hu
  have ho : a-μ*α/(10*κ)=a-μ*b := by dsimp [b];ring
  exact sixth_algebra ht hm ho (b:=p t-γ₀*(t-τ)) (c:=q t-γ₀*(t-τ)) (κ:=κ) (u:=t-τ)
    (δ:=30/7*b^2) (σ:=4*γ/(3*κ)-20/3*b^3) (by rw [hu];ring)


end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space
