module

public import ThreeBody.SpaceFlyoutCoulombImpactReadEnergy

/-! # The first tidal correction of the binary radial momentum and clock -/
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

lemma fourth_power :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => ρ u^4) (4*ν t*ρ t^2) t := by
  filter_upwards [j.dr,j.gap] with t ht hp
  convert! ht.pow 4 using 1
  norm_num
  field_simp

lemma fourth_rate :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => ρ u^4*ν u)
      (ρ t^3*(9*κ+ρ t*(4*massTerm κ ρ ν t+ψ t))) t := by
  filter_upwards [j.dr,j.dw,j.gap,j.mass_identity] with t ht hu hp he
  convert! (ht.pow 4).mul hu using 1
  norm_num
  field_simp
  linarith only [he]

theorem mass_tide (hf : Tendsto (fun t => (ψ t-α)/ρ t^2) (𝓝[≠] τ) (𝓝 (2*γ))) :
    Tendsto (fun t => (massTerm κ ρ ν t - α)/ρ t^2) (𝓝[≠] τ) (𝓝 γ) := by
  have ht : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => ν u^2-2*κ*ρ u-α*ρ u^2)
      (2*ν t*ψ t-α*(2*ν t)) t := by
    filter_upwards [j.mass_rate,j.square_rate] with t ht hu
    exact ht.sub (hu.const_mul α)
  have hd : ∀ᶠ t in 𝓝[≠] τ, 4*ν t*ρ t^2 ≠ 0 := by
    filter_upwards [j.gap,j.moving] with t hp hv
    exact mul_ne_zero (mul_ne_zero (by norm_num) hv) (pow_ne_zero _ hp.ne')
  have hx : Tendsto (fun u => ν u^2-2*κ*ρ u-α*ρ u^2) (𝓝[≠] τ) (𝓝 0) := by
    simpa using ((j.pairing_limit.pow 2).sub
      (j.length.const_mul (2*κ))).sub ((j.length.pow 2).const_mul α)
  have hl : Tendsto (fun t => (2*ν t*ψ t-α*(2*ν t))/(4*ν t*ρ t^2)) (𝓝[≠] τ) (𝓝 γ) := by
    have hr := hf.div_const 2
    rw [mul_div_cancel_left₀ _ two_ne_zero] at hr
    apply hr.congr'
    filter_upwards [j.gap,j.moving] with t hp hv
    field_simp
    ring
  apply (HasDerivAt.lhopital_zero_nhdsNE ht j.fourth_power hd hx
    (by simpa using j.length.pow 4) hl).congr'
  filter_upwards [j.gap] with t hp
  rw [massTerm]
  field_simp

lemma tidal_rate (hc : 5*κ*c₀=2*α) (hb : 7*κ*c₁= -3*c₀*α) :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt
      (fun u => ρ u*ν u-3*κ*(u-τ)-c₀*(ρ u^2*ν u)-c₁*(ρ u^3*ν u))
      (ρ t^3*(((massTerm κ ρ ν t-α)/ρ t^2+(ψ t-α)/ρ t^2)
        -c₀*ρ t*(2*((massTerm κ ρ ν t-α)/ρ t^2)+(ψ t-α)/ρ t^2)
        -c₁*(3*massTerm κ ρ ν t+ψ t))) t := by
  filter_upwards [j.main_rate,j.second_rate,j.third_rate,j.gap] with t ht hs hr hp
  convert! (ht.sub (hs.const_mul c₀)).sub (hr.const_mul c₁) using 1
  have hx : ρ t^2*((massTerm κ ρ ν t-α)/ρ t^2) = massTerm κ ρ ν t-α :=
    mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')
  have hy : ρ t^2*((ψ t-α)/ρ t^2) = ψ t-α := mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')
  linear_combination ρ t*(hc + ρ t*hb + (1-2*c₀*ρ t)*hx + (1-c₀*ρ t)*hy)

end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space
