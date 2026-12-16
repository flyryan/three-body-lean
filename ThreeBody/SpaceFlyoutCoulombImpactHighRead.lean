module

public import ThreeBody.SpaceFlyoutCoulombImpactHighProduct

/-! # Identifying the tidal acceleration coefficient in ordinary time -/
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
namespace Arc
variable (j : Arc κ α τ ρ ν ψ)
include j

theorem refined (hm : 0 < μ)
    (hf : Tendsto (fun t => (ψ t-α)/ρ t^2) (𝓝[≠] τ) (𝓝 (2*δ)))
    (hd : Tendsto (fun t => (q t-a-γ*(t-τ))/ρ t^2) (𝓝[≠] τ) (𝓝 (μ*δ/(2*κ))))
    (hp : p =ᶠ[𝓝[≠] τ] fun t => μ/ρ t+q t) :
    Refined τ (firstCoeff κ μ) (a-μ*α/(10*κ)) (30/7*(α/(10*κ))^2*μ^2) γ
      ((4*δ/(3*κ)-20/3*(α/(10*κ))^3)*μ^3) p := by
  have hk := j.mu
  let b := α/(10*κ)
  have he : α=10*κ*b := (mul_div_cancel₀ α (by positivity : 10*κ ≠ 0)).symm
  have hv : Higher τ ρ q a 0 γ (μ*δ/(2*κ)) :=
    ⟨j.scales,by simpa only [zero_mul,sub_zero] using hd⟩
  have hx : Higher τ ρ (fun t => b+(q t-a)/μ) b 0 (γ/μ) (δ/(2*κ)) := by
    have hg := hd.div_const μ
    rw [show μ*δ/(2*κ)/μ=δ/(2*κ) by field_simp] at hg
    refine ⟨j.scales,hg.congr' <| Eventually.of_forall fun t => ?_⟩
    ring
  have ho : a-μ*α/(10*κ)=a-μ*b := by dsimp [b]; ring
  apply read_refined hm ((j.finite_part hm hv.expansion.value).convert hp.symm) _
    hv.expansion.value hp
  apply (high_product (j.higher_normalized hf he) hx).eq
  filter_upwards [j.gap,hp] with t hr hu
  exact centered_algebra hr hm ho hu

end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space
