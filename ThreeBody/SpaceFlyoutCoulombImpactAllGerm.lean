module

public import ThreeBody.SpaceFlyoutCoulombImpactAllAngles
public import ThreeBody.SpaceFlyoutCoulombImpactOneTilt

/-! # The inertia record at a single spatial collision -/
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
/-- For recovery it suffices to align the measurements at a binary.
The other motion may have any labels for its colliding pair. -/
theorem identify (H : MaximalFlight M Q V D f)
    (H' : MaximalFlight M Q' V' D' f')
    (he : M.energyOf Q' V'=M.energyOf Q V)
    (j : Sight M (M.energyOf Q V) D f τ d) (ht : τ∈D')
    (h : Matches (inertiaAt M f) τ (inertiaAt M f') τ)
    (hk : ∀ {g w}, Sight M (M.energyOf Q V) D' g τ w →
      inertiaAt M f'=inertiaAt M g → Twin M (M.energyOf Q V) D f d D' g w τ) :
    ∃ P Z g, Renamed M Q' V' f' M P Z g ∧ MaximalFlight M P Z D' g ∧
      History M D D' f g := by
  obtain ⟨P,Z,g,hr,hg⟩ := h.relocate j.toSite H' ht
  have h₂ : Complete M (M.energyOf Q V) D' g :=
    (hr.energy.symm.trans he) ▸ complete (hr.maximal H')
  obtain ⟨w,k⟩ := (Site.mk h₂.toFlight ht hg).sight
  rcases (hk k hr.inertia).resolve (complete H) h₂ with hw|⟨hm,hw⟩
  · exact ⟨_,_,_,hr,hr.maximal H',hw.history⟩
  have hj := hr.swap_equal hm
  exact ⟨_,_,_,hj,hj.maximal H',hw.history⟩

/-- One local record of barycentric inertia around one binary contact
determines the entire centered motion at fixed masses, gravity and energy.
The other motion need not be known to collide. -/
theorem from_one_germ (H : MaximalFlight M Q V D f)
    (H' : MaximalFlight M Q' V' D' f')
    (he : M.energyOf Q' V'=M.energyOf Q V)
    (hs : τ∈D) (ht : τ∈D') (hb : lengthAt f τ=0)
    (hr : inertiaAt M f =ᶠ[𝓝 τ] inertiaAt M f') :
    ∃ P Z g, Renamed M Q' V' f' M P Z g ∧ MaximalFlight M P Z D' g ∧
      History M D D' f g := by
  obtain ⟨d,j⟩ := (Site.mk (complete H).toFlight hs hb).sight
  apply identify H H' he j ht (j.nine_germ hr).eight.seven
  intro g w k hg
  rw [hg] at hr
  exact twin_of_germ j k hr

end Impact

end Tidal.LongRange

end ThreeBody.Space
