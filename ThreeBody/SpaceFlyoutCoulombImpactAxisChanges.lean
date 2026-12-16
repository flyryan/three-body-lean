module

public import ThreeBody.SpaceFlyoutCoulombImpactAlike

/-! # The axial-speed square and the fifth angular term -/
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

namespace Multipole

def directionSpeed (M : Masses) (f : ℝ → Triple3) (τ : ℝ) (d : E) :=
  A2 M * (3/2 * ⟪deriv (jacobi M f) τ,d⟫^2/reach M f τ^5)

def directionalSkew (M : Masses) (f : ℝ → Triple3) (τ : ℝ) (d : E) :=
  A3 M*H3 ⟪jacobi M f τ,d⟫ (reach M f τ^2) ⟪deriv (jacobi M f) τ,d⟫
    (swell M f τ)/reach M f τ^7

def directedFifth (M : Masses) (f : ℝ → Triple3) (τ : ℝ) (d : E) :=
  A5 M*(L5 ⟪jacobi M f τ,d⟫ (reach M f τ^2)/reach M f τ^11)

end Multipole


namespace Twin
variable (l : Twin M e D f d D' f' w τ)
include l

lemma quad_change :
    Tendsto (fun t => (C2 M f t - C2 M f' t)/(t-τ)^2) (𝓝[≠] τ)
      (𝓝 (directionSpeed M f τ d-directionSpeed M f' τ w)) := by
  have hh := Multipole.second l.j.line l.j.range2
  have hk := Multipole.second l.k.line l.k.range2
  have hc : L2 ⟪jacobi M f τ,d⟫ (reach M f τ^2)=
      L2 ⟪jacobi M f' τ,w⟫ (reach M f' τ^2) := by rw [L2,L2,l.angle_sq,l.reach_aligned]
  rw [hc,l.swell_aligned,mul_assoc (3:ℝ),l.antenna,←mul_assoc] at hh
  have hv := (l.divided 5 l.headroom (hh.diff hk) hk.value).const_mul (A2 M)
  convert! hv.congr' _ using 2
  · rw [directionSpeed,directionSpeed,l.reach_aligned,l.outer_accel]
    linear_combination -3*A2 M/(reach M f' τ)^5*l.radial_bend
  filter_upwards with t
  simp only [C2]
  ring

lemma quartic_change :
    ∃ z, Tendsto (fun t => (C4 M f t-C4 M f' t)/(t-τ)) (𝓝[≠] τ) (𝓝 z) := by
  obtain ⟨_,_,hh⟩ := Multipole.fourth l.j.line l.j.range2
  obtain ⟨_,_,hk⟩ := Multipole.fourth l.k.line l.k.range2
  rw [l.fourth_value] at hh
  have hd := hh.slope.sub hk.slope
  simp only [←sub_div,sub_sub_sub_cancel_right] at hd
  have hv := (l.divided 9 l.headroom_one hd hk.value).const_mul (A4 M)
  refine ⟨_,hv.congr' ?_⟩
  filter_upwards with t
  simp only [C4]
  ring

lemma fifth_change :
    Tendsto (fun t => C5 M f t - C5 M f' t) (𝓝[≠] τ)
      (𝓝 (directedFifth M f τ d-directedFifth M f' τ w)) :=
  l.j.fifth.sub l.k.fifth

end Twin

end Impact

end Tidal.LongRange

end ThreeBody.Space
