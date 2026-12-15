module

public import ThreeBody.SpaceFlyoutCoulombStable

/-! # Seven exact classes from a coarse record with unknown timing errors -/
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
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Inertia
open Ejection.Cycle (masses)
open Forward (score)
variable {p : ℝ → ℝ} {q d₀ z₀ : ℝ}
open Channel (signature)
variable {N N' : Masses}

open Ejection (diameter)
open Detection (innerRadius outerRadius rho)
local notation "rot" => Ejection.Cycle.next
variable {m m' : Mode}

variable {σ y₀ r₀ p₁ p₂ : ℝ → ℝ} {K H₀ : ℝ}

variable (H : MaximalFlight M Q V D f) (hd : Ici 0 ⊆ D)
  (sam : Sample (inertiaAt M f) p₁ σ K)
include H hd sam

theorem measured (h : Reading M (inertiaAt M f) m) : Reading M p₁ m := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨hi,h⟩
  · exact Or.inl ⟨rfl,sam.preserves_limited h⟩
  · have hw := coverage H hd ((visits_iff _).mp h).2
    exact Or.inr (Or.inl ⟨rfl,sam.preserves_visits hw h⟩)
  exact Or.inr (Or.inr ⟨sam.preserves_divergence hi,sam.stable h⟩)

theorem measured_iff (m : Mode) :
    Reading M p₁ m ↔ Reading M (inertiaAt M f) m := by
  refine ⟨?_,measured H hd sam⟩
  intro h
  obtain ⟨n,hn,_⟩ := reading_exists H hd
  exact (h.unique (measured H hd sam hn)).symm ▸ hn

/-- Bounded timing error, arbitrary bias and no derivative measurements.
The observer needs neither the error bound nor the actual sampling times. -/
theorem robust :
    (∃! m, Reading M p₁ m) ∧ (∀ m, Reading M p₁ m ↔ Fate M f m) ∧
    (∀ m, Reading M p₁ m → Detail M (M.energyOf Q V) D f m) := by
  simp only [measured_iff H hd sam]
  exact ⟨reading_exists H hd,reading_iff H hd,fun _ h => detail H hd h⟩

/-- If a single record could come from either of two launches of the same
masses, those launches have exactly the same physical classification. -/
theorem compatible {Q' V' : Triple3} {D' : Set ℝ} {g : ℝ → Triple3}
    (H' : MaximalFlight M Q' V' D' g) (hd' : Ici 0 ⊆ D')
    (sam' : Sample (inertiaAt M g) p₁ y₀ H₀) :
    ∀ m, Fate M f m ↔ Fate M g m := by
  intro m
  exact ((robust H hd sam).2.1 m).symm.trans ((robust H' hd' sam').2.1 m)

end Inertia

end Tidal.LongRange

end ThreeBody.Space
