module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoQuad

/-! # The degree-nine force term from motion of the octupole -/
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

def skewChange (M : Masses) (f : ℝ → Triple3) (τ : ℝ) (d : E) :=
  binding M^3*directionalSkew M f τ d

lemma static_cubic (M : Masses) (f : ℝ → Triple3) (τ : ℝ) (d : E)
    (hr : 0<‖jacobi M f τ‖) :
    pedestal M f τ 3 7 (A3 M)*L3 ⟪jacobi M f τ,d⟫ (reach M f τ^2) =
    coreWeight M * (binding M * octupole M (jacobi M f τ) d) := by
  rw [pedestal,A3,A2,L3,coreWeight,octupole,oddPart,reach]
  field_simp

lemma moving_cubic (M : Masses) (f : ℝ → Triple3) (τ : ℝ) (d : E) :
    pedestal M f τ 3 7 (A3 M)*H3 ⟪jacobi M f τ,d⟫ (reach M f τ^2)
      ⟪deriv (jacobi M f) τ,d⟫ (swell M f τ) = skewChange M f τ d := by
  rw [pedestal,skewChange,directionalSkew]
  ring

lemma Time2.linear (h : Time2 τ p a b c) (k : Time2 τ q a r v) :
    Diff τ 3 p q (b-r) := by
  apply toDiff1
  apply (h.slope.sub k.slope).congr'
  filter_upwards with t
  ring

namespace Duo
variable (l : Duo M N e D f d D' f' w τ α)
include l

lemma cubic : Diff τ 9 (fun t => lengthAt f t^3*C3 M f t)
    (fun t => lengthAt f' t^3*C3 N f' t) (α^3*(skewChange M f τ d-skewChange N f' τ w)) := by
  obtain ⟨_,hj⟩ := Multipole.third l.j.line l.j.range2
  obtain ⟨_,hk⟩ := Multipole.third l.k.line l.k.range2
  have h := hj.scale (pedestal M f τ 3 7 (A3 M))
  have h' := hk.scale (pedestal N f' τ 3 7 (A3 N))
  rw [static_cubic _ _ _ _ l.j.radius_pos,moving_cubic,l.core,l.octupoles,
    ←static_cubic _ _ _ _ l.k.radius_pos] at h
  rw [moving_cubic] at h'
  exact l.combine (n:=3) (i:=2) (k:=6) (a:=A3 M) (b:=A3 N)
    (h.linear h') hj.value hk.value (by decide)

end Duo

end Impact

end Tidal.LongRange

end ThreeBody.Space
