module

public import ThreeBody.SpaceFlyoutCoulombImpactRowScale

/-! # The additional observation at degree seventeen -/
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
open ContactSeries

lemma Jet.next_iff (h : Jet n p s q t) :
    Jet (n+1) p s q t ↔ term (chart p s) (n+1)=term (chart q t) (n+1) := by
  rw [term_jet]
  refine ⟨fun h => h _ le_rfl,?_⟩
  intro hh k hk
  rcases Nat.eq_or_lt_of_le hk with rfl|hlt
  · exact hh
  · exact (term_jet p q s t n).mp h k (Nat.le_of_lt_succ hlt)

namespace DuoPlus
variable (l : DuoPlus M N e D f d D' f' w τ α)
include l

theorem difference17 (H : MaximalFlight M Q V D f) (H' : MaximalFlight N Q' V' D' f')
    (ho : Sundman.ordinary Q) (ho' : Sundman.ordinary Q') :
    term (chart (inertiaAt M f) τ) 17-term (chart (inertiaAt N f') τ) 17=
    (27/374*α^4)*(quarticRate M (jacobi M f τ) (deriv (jacobi M f) τ) d-
      quarticRate N (jacobi N f' τ) (deriv (jacobi N f') τ) w) := by
  rw [row17_scaled l.j l.positive l.root H ho,
    row17_scaled l.k l.positive (l.residue ▸ l.root) H' ho',
    l.ratio,l.internal_eq,l.core,l.nine.rate l.j l.k,l.skew_eq,l.octupoles]
  ring

end DuoPlus

/-- At a common exterior marker and energy, after the first sixteen
orders the only new scalar is the fourth multipole rate. -/
theorem Jet.seventeen (h : Jet 16 (inertiaAt M f) τ (inertiaAt N f') τ)
    (H : MaximalFlight M Q V D f) (H' : MaximalFlight N Q' V' D' f')
    (ho : Sundman.ordinary Q) (ho' : Sundman.ordinary Q') (j : Sight M e D f τ d)
    (k : Sight N e D' f' τ w) (hm : Inertia.marker M=Inertia.marker N) :
    Jet 17 (inertiaAt M f) τ (inertiaAt N f') τ ↔
      quarticRate M (jacobi M f τ) (deriv (jacobi M f) τ) d =
        quarticRate N (jacobi N f' τ) (deriv (jacobi N f') τ) w := by
  obtain ⟨α,hα,h₃⟩ := positive_cube (one_div_pos.mpr (sig_pos M))
  have l : DuoPlus M N e D f d D' f' w τ α :=
    ⟨⟨j,k,recordAt H ho j.here,recordAt H' ho' k.here,h.mono (by decide),hm,hα,h₃⟩,
      h.mono (by decide)⟩
  rw [h.next_iff,← sub_eq_zero,l.difference17 H H' ho ho',mul_eq_zero]
  exact (or_iff_right (by positivity : 27/374*α^4≠0)).trans sub_eq_zero

end Impact

end Tidal.LongRange

end ThreeBody.Space
