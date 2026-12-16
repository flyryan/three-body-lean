module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownOrbit
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterKnownExact

/-! # Sharp order twenty over known mass lists, at every gravity scale -/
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
namespace ContactSeries
namespace Resolution

open Program.ProofBox.Cluster

/-- A uniform order at a specified gravitational constant. The mass
list may vary between observation problems but is fixed for each
comparison. -/
def UniformOrder (G : ℝ) (n : ℕ) : Prop := ∀ M : Masses, M.G=G → Suffices M n

/-- Some fixed, pairwise unequal masses require the prefix through
order twenty at every positive gravity scale. -/
theorem worst_masses (G : ℝ) (hG : 0<G) :
    ∃ M : Masses, M.G=G ∧ Known.Ratios M ∧ ¬SixteenRange M ∧
      ∀ n, Suffices M n ↔ 20≤n := by
  obtain ⟨M,hg,hr,hb⟩ := Known.exactly_twenty G hG
  obtain ⟨_,_,_,_,_,_,_,_,j,_,hk⟩ := hb.exists
  have hn : ∀ n, Suffices M n ↔ 20≤n := by
    intro n
    exact ⟨fun h => (hk n).1.mp (h j.left j.day j.hit),suffices_of_twenty M⟩
  refine ⟨M,hg,hr,?_,hn⟩
  intro h
  exact (by decide : ¬20≤16) ((hn 16).mp ((sixteen_iff h).mpr le_rfl))

/-- Exact uniform cutoff for determining the full maximal orbit from
the size graph at a binary, given only the masses and gravity. -/
theorem sharp (G : ℝ) (hG : 0<G) (n : ℕ) : UniformOrder G n ↔ 20≤n := by
  obtain ⟨M,h,_,_,he⟩ := worst_masses G hG
  exact ⟨fun k => (he n).mp (k M h), fun hn A _ => suffices_of_twenty A hn⟩

theorem minimum (G : ℝ) (hG : 0<G) : IsLeast {n : ℕ | UniformOrder G n} 20 :=
  ⟨(sharp G hG 20).mpr le_rfl,fun n h => (sharp G hG n).mp h⟩

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
