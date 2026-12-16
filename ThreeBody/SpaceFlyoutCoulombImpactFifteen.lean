module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoFifteen

/-! # The fifteenth order separates the weighted odd directional velocities -/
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

theorem Jet.fifteen (h : Jet 14 (inertiaAt M f) τ (inertiaAt N f') τ)
    (a : RecordAt (inertiaAt M f) τ) (b : RecordAt (inertiaAt N f') τ)
    (j : Sight M e D f τ d) (k : Sight N e D' f' τ w) (hm : Inertia.marker M=Inertia.marker N) :
    Jet 15 (inertiaAt M f) τ (inertiaAt N f') τ ↔
      skewChange M f τ d=skewChange N f' τ w := by
  obtain ⟨α,hα,h₃⟩ := positive_cube (one_div_pos.mpr (sig_pos M))
  exact Duo.fifteen ⟨j,k,a,b,h.mono (by decide),hm,hα,h₃⟩ h

lemma Matches.quartic_fixed (h : Matches (inertiaAt M f) s (inertiaAt M f') t)
    (j : Sight M e D f s d) (k : Sight M e D' f' t w) :
    quartic M (jacobi M f s) d = quartic M (jacobi M f' t) w := by
  have hr := (h.fixed j k).1.nx
  have ha := h.projection_sq j k
  have hh (z : ℝ) : z^4=(z^2)^2 := by ring
  rw [quartic,quartic,L4,L4,hr,hh ⟪jacobi M f s,d⟫,hh ⟪jacobi M f' t,w⟫,ha]

theorem Jet.fixed_fourteen (h : Jet 13 (inertiaAt M f) τ (inertiaAt M f') τ)
    (a : RecordAt (inertiaAt M f) τ) (b : RecordAt (inertiaAt M f') τ)
    (j : Sight M e D f τ d) (k : Sight M e D' f' τ w) :
    Jet 14 (inertiaAt M f) τ (inertiaAt M f') τ :=
  (h.fourteen a b j k rfl).mpr
    ((h.nine a b j.toSite k.toSite).eight.seven.quartic_fixed j k)

theorem Jet.fixed_fifteen (h : Jet 13 (inertiaAt M f) τ (inertiaAt M f') τ)
    (a : RecordAt (inertiaAt M f) τ) (b : RecordAt (inertiaAt M f') τ)
    (j : Sight M e D f τ d) (k : Sight M e D' f' τ w) :
    Jet 15 (inertiaAt M f) τ (inertiaAt M f') τ ↔
      directionalSkew M f τ d=directionalSkew M f' τ w := by
  rw [(h.fixed_fourteen a b j k).fifteen a b j k rfl,skewChange,skewChange,
    mul_right_inj' (pow_pos (binding_pos M) _).ne']

end Impact

end Tidal.LongRange

end ThreeBody.Space
