module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoShift

/-! # How spectator acceleration and shapeBending of the collision ray enter the quadrupole -/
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

lemma Site.radial_force (j : Site M e D f τ) :
    ⟪jacobi M f τ,Ejection.force M f τ⟫ = -Detection.gravity M / ‖jacobi M f τ‖ := by
  have hh := j.radius_pos
  rw [j.force_at,pull,norm_neg,real_inner_smul_right,real_inner_smul_right,
    inner_neg_right,real_inner_self_eq_norm_sq]
  field_simp

lemma Sight.shape_data (j : Sight M e D f τ d) :
    pedestal M f τ 2 5 (A2 M) *
      (3*(⟪deriv (jacobi M f) τ,d⟫^2+⟪jacobi M f τ,d⟫*tug M (jacobi M f τ) d)-
       (‖deriv (jacobi M f) τ‖^2+⟪jacobi M f τ,Ejection.force M f τ⟫)) =
    shapePower M (jacobi M f τ) (deriv (jacobi M f) τ) d := by
  have hh := j.radius_pos
  rw [j.radial_force,pedestal,reach,shapePower,tug]
  field_simp
  ring

def shapeBending (M : Masses) (x y d : E) := (shapePower M x y d+bendPower M x d)/2

lemma Sight.bend_data (j : Sight M e D f τ d) :
    pedestal M f τ 2 5 (A2 M) *
      ((3*(⟪deriv (jacobi M f) τ,d⟫^2+2*⟪jacobi M f τ,d⟫*
        deflection M (jacobi M f τ) d)-
       (‖deriv (jacobi M f) τ‖^2+⟪jacobi M f τ,Ejection.force M f τ⟫))/2) =
    shapeBending M (jacobi M f τ) (deriv (jacobi M f) τ) d := by
  rw [shapeBending,←j.shape_data,bendPower,pedestal,reach,deflection]
  ring

namespace DuoPlus
variable (l : DuoPlus M N e D f d D' f' w τ α)
include l

lemma second_term : Diff τ 10 (fun t => lengthAt f t^2*C2 M f t)
    (fun t => lengthAt f' t^2*C2 N f' t)
    (α^2*(shapeBending M (jacobi M f τ) (deriv (jacobi M f) τ) d -
      shapeBending N (jacobi N f' τ) (deriv (jacobi N f') τ) w)) := by
  have hj := Multipole.second l.j.line l.j.range2
  have hk := Multipole.second l.k.line l.k.range2
  have h := hj.scale (pedestal M f τ 2 5 (A2 M))
  have h' := hk.scale (pedestal N f' τ 2 5 (A2 N))
  rw [l.j.static_quad,l.j.static_speed,l.core,l.tides,l.nine.rate l.j l.k,l.ratio,
    ←l.k.static_quad,←l.k.static_speed,l.j.bend_data] at h
  rw [l.k.bend_data] at h'
  exact l.extend (n:=6) (i:=1) (k:=4) (a:=A2 M) (b:=A2 N)
    (toDiff (h.diff h')) hj.value hk.value (by decide)

end DuoPlus

end Impact

end Tidal.LongRange

end ThreeBody.Space
