module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoWeight

/-! # The quadrupole cancels to the needed order even for different mass ratios -/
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

lemma Sight.static_quad (j : Sight M e D f τ d) :
    pedestal M f τ 2 5 (A2 M)*L2 ⟪jacobi M f τ,d⟫ (reach M f τ^2) =
    coreWeight M/2 * tide M (jacobi M f τ) d := by
  have hr := j.radius_pos
  rw [pedestal,A2,L2,coreWeight,tide_eq hr j.unit,reach]
  field_simp

lemma Sight.static_speed (j : Sight M e D f τ d) :
    pedestal M f τ 2 5 (A2 M)*(3*⟪jacobi M f τ,d⟫*⟪deriv (jacobi M f) τ,d⟫-swell M f τ) =
    coreWeight M/2 * (tideRate M (jacobi M f τ) (deriv (jacobi M f) τ) d +
      5*tide M (jacobi M f τ) d*(swell M f τ/reach M f τ^2)) := by
  have hr := j.radius_pos
  rw [pedestal,A2,coreWeight,tide_eq hr j.unit,tideRate,reach,swell]
  field_simp
  ring

namespace Duo
variable (l : Duo M N e D f d D' f' w τ α)
include l

lemma quad : Diff τ 9 (fun t => lengthAt f t^2*C2 M f t)
    (fun t => lengthAt f' t^2*C2 N f' t) 0 := by
  have hj := Multipole.second l.j.line l.j.range2
  have hk := Multipole.second l.k.line l.k.range2
  have h := hj.scale (pedestal M f τ 2 5 (A2 M))
  have h' := hk.scale (pedestal N f' τ 2 5 (A2 N))
  rw [l.j.static_quad,l.j.static_speed,l.core,l.tides,l.nine.rate l.j l.k,l.ratio,
    ←l.k.static_quad,←l.k.static_speed] at h
  have he := l.combine (n:=5) (i:=1) (k:=4) (a:=A2 M) (b:=A2 N)
    ((toDiff (h.diff h')).lower (by decide : 5<3*2)) hj.value hk.value (by decide)
  rw [mul_zero] at he
  exact he

end Duo

end Impact

end Tidal.LongRange

end ThreeBody.Space
