module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoFourteen

/-! # Order fourteen recovers the normalized quartic moment -/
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

/-- For two impacts at the same time with the same centered energy and
outer marker, the first nine observations leave just the quartic moment
to determine the fourteenth order of the inertia trace. -/
theorem Jet.fourteen (h : Jet 13 (inertiaAt M f) τ (inertiaAt N f') τ)
    (a : RecordAt (inertiaAt M f) τ) (b : RecordAt (inertiaAt N f') τ)
    (j : Sight M e D f τ d) (k : Sight N e D' f' τ w) (hm : Inertia.marker M=Inertia.marker N) :
    Jet 14 (inertiaAt M f) τ (inertiaAt N f') τ ↔
      Impact.quartic M (jacobi M f τ) d = Impact.quartic N (jacobi N f' τ) w := by
  obtain ⟨α,hα,h₃⟩ := positive_cube (one_div_pos.mpr (sig_pos M))
  exact Duo.fourteen ⟨j,k,a,b,h,hm,hα,h₃⟩

theorem Jet.quartic (h : Jet 14 (inertiaAt M f) τ (inertiaAt N f') τ)
    (a : RecordAt (inertiaAt M f) τ) (b : RecordAt (inertiaAt N f') τ)
    (j : Sight M e D f τ d) (k : Sight N e D' f' τ w) (hm : Inertia.marker M=Inertia.marker N) :
    Impact.quartic M (jacobi M f τ) d = Impact.quartic N (jacobi N f' τ) w :=
  ((h.mono (by decide : 13≤14)).fourteen a b j k hm).mp h

end Impact

end Tidal.LongRange

end ThreeBody.Space
