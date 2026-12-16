module

public import ThreeBody.SpaceFlyoutCoulombImpactRelocate

/-! # One spatial impact determines the translated trajectory at a nonexceptional viewing angle -/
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
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
open Ejection.Cycle (labels masses)
open Inertia (Listed marker)
variable {N₁ N₂ : Masses} {h₀ a₁ a₂ δ₁ δ₂ : ℝ}
variable {θ₀ σ₀ σ₁ θ₁ γ₁ h₁ : ℝ}

open Ejection.Frame (send)
variable {O : E ≃ₗᵢ[ℝ] E} {z' : ℝ → Phase}
open Congruence.Transpose (swap)
open ThreeBody.Relabel (reverse)
variable {R : ℝ → ℝ → Prop}
local notation "rot" => Ejection.Cycle.next

/-- One measured collision is enough. No collision or orientation is assumed
for the competing observation, and the two sites can have different clocks. -/
theorem Nine.determine (h : Nine (inertiaAt M f) s (inertiaAt M f') t)
    (j : Sight M e D f s d) (H : MaximalFlight M Q V D f)
    (H' : MaximalFlight M Q' V' D' f') (ht : t∈D')
    (he : M.energyOf Q V=e) (he' : M.energyOf Q' V'=e)
    (hz : ⟪jacobi M f s,d⟫ ≠ 0) (hn : M.m₂≠M.m₃ → ¬Nodal (jacobi M f s) d) :
    ∃ P Z g, Renamed M Q' V' f' M P Z g ∧ MaximalFlight M P Z D' g ∧
      Linked M D D' f g s t := by
  obtain ⟨P,Z,g,hr,hg⟩ := h.eight.seven.relocate j.toSite H' ht
  have h₁ : Complete M e D f := he ▸ complete H
  have h₂ : Complete M e D' g := (hr.energy.symm.trans he') ▸ complete (hr.maximal H')
  obtain ⟨w,k⟩ := (Site.mk h₂.toFlight ht hg).sight
  rw [hr.inertia] at h
  rcases h.resolve j k h₁ h₂ hz hn with hw|⟨hm,hw⟩
  · exact ⟨_,_,_,hr,hr.maximal H',hw⟩
  have hj := hr.swap_equal hm
  exact ⟨_,_,_,hj,hj.maximal H',hw⟩

theorem from_tilted_germ (H : MaximalFlight M Q V D f)
    (H' : MaximalFlight M Q' V' D' f')
    (j : Sight M (M.energyOf Q V) D f s d)
    (he : M.energyOf Q' V'=M.energyOf Q V)
    (ht : s∈D') (hr : inertiaAt M f =ᶠ[𝓝 s] inertiaAt M f')
    (hz : ⟪jacobi M f s,d⟫ ≠ 0) (hn : M.m₂≠M.m₃ → ¬Nodal (jacobi M f s) d) :
    ∃ P Z g, Renamed M Q' V' f' M P Z g ∧ MaximalFlight M P Z D' g ∧ History M D D' f g := by
  obtain ⟨P,Z,g,hg,h',hh⟩ := (j.nine_germ hr).determine j H H' ht rfl he hz hn
  exact ⟨P,Z,g,hg,h',hh.history⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
