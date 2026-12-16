module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterSlopeWitness
public import ThreeBody.SpaceFlyoutCoulombImpactAlternativesBoundary

/-! # Exact threshold with fixed unequal masses and unknown energy -/
@[expose] public section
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
namespace ContactSeries
namespace Program
namespace ProofBox
open Enclosures
open Engine (num)
local infixl:65 " +ₚ " => Engine.add
local infixl:65 " -ₚ " => Engine.sub
local infixl:70 " *ₚ " => Engine.mul
local infixl:70 " /ₚ " => Engine.byNat
namespace Cluster

namespace Slope

open Alternatives

theorem Witness.boundary (j : Witness M Q V Q' V' f f' t) :
    Boundary 18 M Q V Q' V' univ univ f f' t :=
  ⟨j.first.maximal,j.second.maximal,mem_univ _,mem_univ _,collision j.first.hit,
    by decide,j.energy_ne,j.series.same,j.series.split⟩

/-- Exactly two orbits up to a single isometry, translation and common drift.
All names are fixed because the masses are pairwise different. -/
theorem Witness.named (j : Witness M Q V Q' V' f f' t) (r₀ : Ratios M)
    {Q₀ V₀ : Triple3} {D₀ : Set ℝ} {f₀ : ℝ → Triple3}
    (L : MaximalFlight M Q₀ V₀ D₀ f₀) :
    (t∈D₀ ∧ Jet 18 (inertiaAt M f) t (inertiaAt M f₀) t) ↔
      Congruence.Together Q V Q₀ V₀ univ D₀ f f₀ ∨
      Congruence.Together Q' V' Q₀ V₀ univ D₀ f' f₀ := by
  obtain ⟨h₂,h₃⟩ := r₀.ordering
  rw [j.boundary.both L]
  constructor
  · exact Or.imp (fun h => h.named (h₂.trans h₃).ne' h₃.ne' h₂.ne)
      (fun h => h.named (h₂.trans h₃).ne' h₃.ne' h₂.ne)
  exact Or.imp (fun h => ⟨.abc,rfl,h⟩) (fun h => ⟨.abc,rfl,h⟩)

/-- Each of the two records determines its own full orbit precisely from
order nineteen on, with only the mass list and gravity prescribed. -/
theorem exactly_nineteen (G : ℝ) (hG : 0<G) :
    ∃ M : Masses, M.G=G ∧ Ratios M ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Q V Q' V' f f',
        Witness M Q V Q' V' f f' t ∧
        Boundary 18 M Q V Q' V' univ univ f f' t ∧
        ¬FixedOrbit M Q V Q' V' univ univ f f' ∧
        ∀ n, (Identifies n M Q V univ f t ↔ 19≤n) ∧
          (Identifies n M Q' V' univ f' t ↔ 19≤n) := by
  obtain ⟨M,he,hb,hh⟩ := eighteen G hG
  refine ⟨M,he,hb,?_⟩
  filter_upwards [hh] with t ht
  obtain ⟨_,_,_,_,_,_,j⟩ := ht
  exact ⟨_,_,_,_,_,_,j,j.boundary,j.boundary.separated,
    fun n => ⟨j.boundary.threshold n,j.boundary.reverse.threshold n⟩⟩

/-- Nineteen is the least order uniform over fixed-mass comparisons at
nonstationary observations, at any prescribed positive gravity. -/
theorem moving_sharp (G : ℝ) (hG : 0<G) (n : ℕ) :
    (∀ M : Masses, M.G=G → Resolution.MovingOrder M n) ↔ 19≤n := by
  refine ⟨fun h => ?_,fun hn M _ => Resolution.moving_upper M hn⟩
  obtain ⟨M,hg,_,hw⟩ := exactly_nineteen G hG
  obtain ⟨_,_,_,_,_,_,_,j,hb,_,hi⟩ := hw.exists
  exact (hi n).1.mp (h M hg j.first.maximal (mem_univ _) hb.hit
    (by linarith only [j.first.slope]))

end Slope

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
