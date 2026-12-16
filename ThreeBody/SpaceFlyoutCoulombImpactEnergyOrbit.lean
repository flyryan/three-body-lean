module

public import ThreeBody.SpaceFlyoutCoulombImpactEnergyPhysical

/-! # Removing supplied energy and angular momentum at equal-partner contacts -/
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

/-- Unknown total energy, unknown competing collision label. Each observer
may center the cube-root clock on a different instant. -/
theorem Jet.pair_base
    (h : Jet 12 (inertiaAt M f) s (inertiaAt M f') t)
    (H : MaximalFlight M Q V D f) (H' : MaximalFlight M Q' V' D' f')
    (hs : s∈D) (ht : t∈D') (hb : lengthAt f s=0) (same : M.m₂=M.m₃)
    (last : M.m₁ ≤ 11*(M.m₂+M.m₃) ∨ Jet 14 (inertiaAt M f) s (inertiaAt M f') t) :
    M.energyOf Q V=M.energyOf Q' V' := by
  have hk := recordAt H (H.position ▸ regular_start H) hs
  have hl := recordAt H' (H'.position ▸ regular_start H') ht
  obtain ⟨d,j⟩ := (Site.mk H.flight hs hb).sight
  obtain ⟨P,Z,g,hr,hg⟩ := (h.mono (by decide : 4≤12)).relocate j.toSite H' ht hk hl
  obtain ⟨w,k⟩ := (Site.mk (hr.maximal H').flight ht hg).sight
  rw [hr.inertia] at h last
  exact (ContactSeries.PairEnergy.energy H (hr.maximal H') j k same h last).trans hr.energy.symm



/-- Unknown total energy, unknown competing collision label. Each observer
may center the cube-root clock on a different instant. -/
theorem Jet.equal_pair_energy
    (h : Jet 14 (inertiaAt M f) s (inertiaAt M f') t)
    (H : MaximalFlight M Q V D f) (H' : MaximalFlight M Q' V' D' f')
    (hs : s∈D) (ht : t∈D') (hb : lengthAt f s=0) (same : M.m₂=M.m₃) :
    M.energyOf Q V=M.energyOf Q' V' := by
  exact (h.mono (by decide : 12≤14)).pair_base H H' hs ht hb same (Or.inr h)

/-- Exact threshold at the lower observation order, including equality. -/
theorem Jet.equal_pair_twelve
    (h : Jet 12 (inertiaAt M f) s (inertiaAt M f') t)
    (H : MaximalFlight M Q V D f) (H' : MaximalFlight M Q' V' D' f')
    (hs : s∈D) (ht : t∈D') (hb : lengthAt f s=0) (same : M.m₂=M.m₃)
    (limit : M.m₁ ≤ 11*(M.m₂+M.m₃)) :
    M.energyOf Q V=M.energyOf Q' V' :=
  h.pair_base H H' hs ht hb same (Or.inl limit)

/-- If the colliding masses agree, the universal order sixteen still
determines all pair lengths without a supplied energy or spin. -/
theorem equal_pair_orbit
    (H : MaximalFlight M Q V D f) (H' : MaximalFlight M Q' V' D' f')
    (hs : τ∈D) (ht : τ∈D') (hb : lengthAt f τ=0) (same : M.m₂=M.m₃)
    (h : Jet 16 (inertiaAt M f) τ (inertiaAt M f') τ) :
    ∃ P Z g, Renamed M Q' V' f' M P Z g ∧ MaximalFlight M P Z D' g ∧
      History M D D' f g := by
  have he := (h.mono (by decide : 14≤16)).equal_pair_energy H H' hs ht hb same
  exact from_sixteen H H' (H.position ▸ regular_start H) (H'.position ▸ regular_start H')
    he.symm hs ht hb h

end Impact

end Tidal.LongRange

end ThreeBody.Space
