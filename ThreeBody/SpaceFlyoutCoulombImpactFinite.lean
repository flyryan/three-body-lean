module

public import ThreeBody.SpaceFlyoutCoulombImpactClock

/-! # Two terms of a singular scalar signal using only rational operations -/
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
def firstCoeff (κ μ : ℝ) := 2/(9*κ)*μ^3

def shortfall (τ η : ℝ) (p : ℝ → ℝ) (t : ℝ) :=
  ((t-τ)^2*p t^3-η)*p t/(3*η)

structure Features (τ η β : ℝ) (p : ℝ → ℝ) : Prop where
  residue : Tendsto (fun t => (t-τ)^2*p t^3) (𝓝[≠] τ) (𝓝 η)
  intercept : Tendsto (shortfall τ η p) (𝓝[≠] τ) (𝓝 β)

lemma Features.unique (h₀ : Features τ η β p) (h₁ : Features τ c₀ α p) :
    η=c₀ ∧ β=α := by
  obtain rfl := tendsto_nhds_unique h₀.residue h₁.residue
  exact ⟨rfl,tendsto_nhds_unique h₀.intercept h₁.intercept⟩

lemma Features.convert (h₀ : Features τ η β p) (he : p =ᶠ[𝓝[≠] τ] q) :
    Features τ η β q :=
  ⟨h₀.residue.congr' (he.mono fun _ ht => by rw [ht]),
    h₀.intercept.congr' (he.mono fun _ ht => by rw [shortfall,shortfall,ht])⟩

lemma feature_positive (hk : 0 < κ) (hm : 0 < μ) : 0 < firstCoeff κ μ := by
  unfold firstCoeff
  positivity

namespace Arc
variable (j : Arc κ α τ ρ ν ψ)
include j


theorem clock_slope :
    Tendsto (fun t => ((t-τ)^2/ρ t^3-2/(9*κ))/ρ t)
      (𝓝[≠] τ) (𝓝 (-α/(15*κ^2))) := by
  have hk := j.mu
  have h₁ := (j.mass_limit.mul (j.corrected.pow 2)).add
    (((j.clock_limit.mul ((j.clock_limit.mul j.length).sub_const 2))).const_mul (2*κ))
  have h₂ := h₁.div_const (9*κ^2)
  rw [show (α*1^2+2*κ*(2*α/(5*κ)*(2*α/(5*κ)*0-2)))/(9*κ^2) = -α/(15*κ^2)
    by field_simp; ring] at h₂
  refine h₂.congr' ?_
  filter_upwards [j.quotient,j.gap] with t ht hr
  rw [ht]
  field_simp
  ring

lemma leading_term (hu : Tendsto q (𝓝[≠] τ) (𝓝 β)) :
    Tendsto (fun t => (t-τ)^2*(μ/ρ t+q t)^3) (𝓝[≠] τ) (𝓝 (firstCoeff κ μ)) := by
  have hx := j.first_clock.mul (((j.length.mul hu).const_add μ).pow 3)
  rw [zero_mul,add_zero] at hx
  refine hx.congr' ?_
  filter_upwards [j.gap] with t ht
  field_simp

lemma slope_term (hu : Tendsto q (𝓝[≠] τ) (𝓝 β)) :
    Tendsto (fun t => ((t-τ)^2*(μ/ρ t+q t)^3-firstCoeff κ μ)/ρ t)
      (𝓝[≠] τ) (𝓝 ((-α/(15*κ^2))*μ^3+(2/(9*κ))*(3*μ^2*β))) := by
  have hs := (j.length.mul hu).const_add μ
  have hh := (j.clock_slope.mul (hs.pow 3)).add
    (((((hs.pow 2).add (hs.mul_const μ)).add_const (μ^2)).mul hu).const_mul (2/(9*κ)))
  rw [zero_mul,add_zero,show μ^2+μ*μ+μ^2 = 3*μ^2 by ring] at hh
  refine hh.congr' ?_
  filter_upwards [j.gap] with t ht
  rw [firstCoeff]
  field_simp
  ring

theorem finite_part (hm : 0 < μ) (hu : Tendsto q (𝓝[≠] τ) (𝓝 β)) :
    Features τ (firstCoeff κ μ) (β-μ*α/(10*κ)) (fun t => μ/ρ t+q t) := by
  refine ⟨j.leading_term hu,?_⟩
  have hk := j.mu
  have hh := ((j.slope_term (μ:=μ) hu).mul
    ((j.length.mul hu).const_add μ)).div_const (3*firstCoeff κ μ)
  rw [zero_mul,add_zero,show ((-α/(15*κ^2))*μ^3+2/(9*κ)*(3*μ^2*β))*μ/(3*firstCoeff κ μ) =
    β-μ*α/(10*κ) by rw [firstCoeff];field_simp;ring] at hh
  refine hh.congr' ?_
  filter_upwards [j.gap] with t ht
  rw [shortfall,div_mul_eq_mul_div]
  field_simp

end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space
