module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoFinish

/-! # Exact scalar inertia comparison through the sixteenth order -/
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

namespace DuoPlus
variable (l : DuoPlus M N e D f d D' f' w τ α)
include l

theorem coefficient_sixteen : Diff τ 16 (inertiaAt M f) (inertiaAt N f')
    (3/3640*α^2*(degree16 M (jacobi M f τ) (deriv (jacobi M f) τ) d -
      degree16 N (jacobi N f' τ) (deriv (jacobi N f') τ) w)) := by
  have h := inertia_response l.one l.two l.sizes (Jet.rate (n:=9) l.one l.two l.early)
    l.force_sixteen.sample_limit
  unfold Diff
  convert! h using 1
  norm_num
  ring

theorem sixteen : Jet 16 (inertiaAt M f) τ (inertiaAt N f') τ ↔
    degree16 M (jacobi M f τ) (deriv (jacobi M f) τ) d =
      degree16 N (jacobi N f' τ) (deriv (jacobi N f') τ) w := by
  have hp := l.positive
  rw [Jet.raise (n:=10) l.through l.one l.two l.force_sixteen]
  simp only [mul_eq_zero,div_eq_zero_iff,OfNat.ofNat_ne_zero,false_or,
    pow_eq_zero_iff (by decide : 2≠0),hp.ne',sub_eq_zero]

end DuoPlus

theorem Jet.sixteen (h : Jet 15 (inertiaAt M f) τ (inertiaAt N f') τ)
    (a : RecordAt (inertiaAt M f) τ) (b : RecordAt (inertiaAt N f') τ)
    (j : Sight M e D f τ d) (k : Sight N e D' f' τ w) (hm : Inertia.marker M=Inertia.marker N) :
    Jet 16 (inertiaAt M f) τ (inertiaAt N f') τ ↔
      degree16 M (jacobi M f τ) (deriv (jacobi M f) τ) d =
      degree16 N (jacobi N f' τ) (deriv (jacobi N f') τ) w := by
  obtain ⟨α,hα,h₃⟩ := positive_cube (one_div_pos.mpr (sig_pos M))
  exact DuoPlus.sixteen ⟨⟨j,k,a,b,h.mono (by decide),hm,hα,h₃⟩,h⟩

/-- An algebraic equivalence given a common value of the exterior mass
marker and the same centered energy. No direction or mass ratio excluded. -/
theorem through_sixteen (a : RecordAt (inertiaAt M f) τ) (b : RecordAt (inertiaAt N f') τ)
    (j : Sight M e D f τ d) (k : Sight N e D' f' τ w) (hm : Inertia.marker M=Inertia.marker N) :
    Jet 16 (inertiaAt M f) τ (inertiaAt N f') τ ↔
      Nine (inertiaAt M f) τ (inertiaAt N f') τ ∧
      quartic M (jacobi M f τ) d = quartic N (jacobi N f' τ) w ∧
      skewChange M f τ d=skewChange N f' τ w ∧
      degree16 M (jacobi M f τ) (deriv (jacobi M f) τ) d =
      degree16 N (jacobi N f' τ) (deriv (jacobi N f') τ) w := by
  constructor
  · intro h
    have h₁ := h.mono (by decide : 13≤16)
    have h₂ := h.mono (by decide : 14≤16)
    have h₃ := h.mono (by decide : 15≤16)
    exact ⟨h₁.nine a b j.toSite k.toSite,h₂.quartic a b j k hm,
      (h₂.fifteen a b j k hm).mp h₃,(h₃.sixteen a b j k hm).mp h⟩
  rintro ⟨h₁,h₂,h₃,h₄⟩
  have h := h₁.jet a b j.pulse
  have he := (h.fourteen a b j k hm).mpr h₂
  exact (((he.fifteen a b j k hm).mpr h₃).sixteen a b j k hm).mpr h₄

end Impact

end Tidal.LongRange

end ThreeBody.Space
