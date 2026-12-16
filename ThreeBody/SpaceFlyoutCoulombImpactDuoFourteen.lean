module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoTerms

/-! # The new term in scalar inertia at order fourteen -/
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

namespace Duo
variable (l : Duo M N e D f d D' f' w τ α)
include l

lemma force_fourteen : Diff τ 8 (sensor (inertiaAt M f)) (sensor (inertiaAt N f'))
    (12/13*(α^4*(quartic M (jacobi M f τ) d-quartic N (jacobi N f' τ) w))) := by
  obtain ⟨a,ha⟩ := Jet.sensor_next (n:=8) l.early l.one l.two
  obtain ⟨hw,ht⟩ := l.potential (by decide : 8≤9) (l.cubic.lower (by decide)) l.quartic_term
  have hh := l.balance (m:=5) ha hw ht (l.power.lower (by decide))
  norm_num at hh
  convert! ha using 1
  linarith only [hh]

/-- Signed difference of inertia at the first order not already fixed by Nine. -/
theorem coefficient_fourteen : Diff τ 14 (inertiaAt M f) (inertiaAt N f')
    (108/1001*α^4*(quartic M (jacobi M f τ) d-quartic N (jacobi N f' τ) w)) := by
  have h := inertia_response l.one l.two l.sizes (Jet.rate (n:=9) l.one l.two l.early)
    l.force_fourteen.sample_limit
  unfold Diff
  convert! h using 1
  norm_num
  ring

theorem fourteen : Jet 14 (inertiaAt M f) τ (inertiaAt N f') τ ↔
    quartic M (jacobi M f τ) d=quartic N (jacobi N f' τ) w := by
  have hp := l.positive
  rw [Jet.raise (n:=8) l.early l.one l.two l.force_fourteen]
  simp only [mul_eq_zero,div_eq_zero_iff,OfNat.ofNat_ne_zero,false_or,
    pow_eq_zero_iff (by decide : 4≠0),hp.ne',sub_eq_zero]

end Duo

end Impact

end Tidal.LongRange

end ThreeBody.Space
