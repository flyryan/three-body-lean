module

public import ThreeBody.SpaceFlyoutCoulombImpactRowSeventeen

/-! # Radial ambiguity is preserved at the seventeenth order -/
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
lemma radial_rate_four (M : Masses) (x d : E) (a : ℝ) (hx : 0<‖x‖) :
    quarticRate M x (a • x) d= -5*a*quartic M x d := by
  rw [quarticRate,ContactSeries.shift₄,quartic,real_inner_smul_right,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  unfold L4
  field_simp
  ring

/-- A radial spectator with the same relative dilation produces no
additional separation at order seventeen, even for distinct mass lists. -/
theorem Jet.radial17 (h : Jet 16 (inertiaAt M f) τ (inertiaAt N f') τ)
    (H : MaximalFlight M Q V D f) (H' : MaximalFlight N Q' V' D' f')
    (ho : Sundman.ordinary Q) (ho' : Sundman.ordinary Q')
    (j : Sight M e D f τ d) (k : Sight N e D' f' τ w)
    (hm : Inertia.marker M=Inertia.marker N)
    (hj : deriv (jacobi M f) τ = a • jacobi M f τ)
    (hk : deriv (jacobi N f') τ = a • jacobi N f' τ) :
    Jet 17 (inertiaAt M f) τ (inertiaAt N f') τ := by
  rw [h.seventeen H H' ho ho' j k hm,hj,hk,radial_rate_four _ _ _ _ j.radius_pos,
    radial_rate_four _ _ _ _ k.radius_pos,
    (h.mono (by decide : 14≤16)).quartic (recordAt H ho j.here) (recordAt H' ho' k.here) j k hm]

end Impact

end Tidal.LongRange

end ThreeBody.Space
