module

public import ThreeBody.SpaceFlyoutCoulombImpactTilt

/-! # A uniform way to pass from angular limits to time differences -/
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

lemma Gentle.from_derivative (h : Scales τ ρ) (hd : HasDerivAt p a τ) :
    Gentle τ ρ p (p τ) := by
  apply Gentle.slope h (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (v:=a)
  exact hd.tendsto_slope.congr' (Eventually.of_forall fun t => slope_def_field _ _ _)

lemma gentle_length (hs : Scales τ ρ)
    (hh : Gentle τ ρ (fun t => ⟪X t,Y t⟫) ⟪x,y⟫)
    (hx : Gentle τ ρ (fun t => ‖X t‖) ‖x‖)
    (he : ∀ᶠ t in 𝓝[≠] τ, ‖Y t‖=1)
    (hp : 0 < ‖x‖) (hz : Tendsto X (𝓝[≠] τ) (𝓝 x))
    (hv : Tendsto Y (𝓝[≠] τ) (𝓝 y)) (a : ℝ) :
    Gentle τ ρ (fun t => ‖X t+(a*ρ t) • Y t‖) ‖x‖ := by
  have hr := (Gentle.fixed τ ρ a).mul (Gentle.gap hs)
  rw [mul_zero] at hr
  have hn := ((hx.pow 2).add (((Gentle.fixed τ ρ 2).mul hr).mul hh)).add (hr.pow 2)
  rw [mul_zero,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at hn
  have hlim := (hz.add (hr.value.smul hv)).norm
  rw [zero_smul,add_zero] at hlim
  refine Gentle.root (hn.eq ?_) hp hlim
  filter_upwards [he] with t ht
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,ht,mul_one,sq_abs]
  ring

lemma gentle_bend (hs : Scales τ ρ)
    (hh : Gentle τ ρ (fun t => ⟪X t,Y t⟫) ⟪x,y⟫)
    (hx : Gentle τ ρ (fun t => ‖X t‖) ‖x‖)
    (he : ∀ᶠ t in 𝓝[≠] τ, ‖Y t‖=1)
    (hp : 0 < ‖x‖) (hz : Tendsto X (𝓝[≠] τ) (𝓝 x))
    (hv : Tendsto Y (𝓝[≠] τ) (𝓝 y)) (hy : ‖y‖=1) (a : ℝ) :
    Gentle τ ρ (fun t => ⟪Y t,bend (X t) (Y t) (a*ρ t)⟫) ⟪y,bend x y 0⟫ := by
  have hn := gentle_length hs hh hx he hp hz hv a
  have hr := (Gentle.fixed τ ρ a).mul (Gentle.gap hs)
  rw [mul_zero] at hr
  rw [inner_bend _ _ hy,zero_smul,add_zero]
  apply (((hn.curveQ hx hh hr hp hp).mul hh).add (hn.curveF hx hh hr hp hp)).eq
  filter_upwards [he] with t ht
  rw [inner_bend _ _ ht]

end Impact

end Tidal.LongRange

end ThreeBody.Space
