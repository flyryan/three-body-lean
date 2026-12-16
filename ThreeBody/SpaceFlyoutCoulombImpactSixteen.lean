module

public import ThreeBody.SpaceFlyoutCoulombImpactJetTwin

/-! # Explicit finite order from one binary with arbitrary collision direction -/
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
lemma Jet.relocate (h : Jet 4 (inertiaAt M f) s (inertiaAt M f') t)
    (j : Site M e D f s) (H' : MaximalFlight M Q' V' D' f') (ht : t ∈ D')
    (h₁ : RecordAt (inertiaAt M f) s) (h₂ : RecordAt (inertiaAt M f') t) :
    ∃ P Z g, Renamed M Q' V' f' M P Z g ∧ lengthAt g t=0 := by
  have hp := h.pulse h₁ h₂ j.pulse
  have hh := (hp.true_mass H' ht M.m₁).mpr ⟨M,Or.inl rfl,rfl,rfl⟩
  exact hh.present Q' V'

/-- At a nonexceptional orientation the tilted contact comparison needs
only order thirteen. Each chart can be centered on its own observation time. -/
theorem from_thirteen (H : MaximalFlight M Q V D f)
    (H' : MaximalFlight M Q' V' D' f')
    (ho : Sundman.ordinary Q) (ho' : Sundman.ordinary Q')
    (he : M.energyOf Q' V'=M.energyOf Q V)
    (j : Sight M (M.energyOf Q V) D f s d) (ht : t ∈ D')
    (hz : ⟪jacobi M f s,d⟫≠0) (hn : M.m₂≠M.m₃ → ¬Nodal (jacobi M f s) d)
    (h : Jet 13 (inertiaAt M f) s (inertiaAt M f') t) :
    ∃ P Z g, Renamed M Q' V' f' M P Z g ∧ MaximalFlight M P Z D' g ∧
      Linked M D D' f g s t := by
  have hk := recordAt H ho j.here
  have hl := recordAt H' ho' ht
  obtain ⟨P,Z,g,hr,hg⟩ := (h.mono (by decide : 4≤13)).relocate j.toSite H' ht hk hl
  suffices hh : Nine (inertiaAt M f) s (inertiaAt M f') t from
    hh.determine j H H' ht rfl he hz hn
  rw [hr.inertia] at h hl ⊢
  exact h.nine hk hl j.toSite (Site.mk (hr.maximal H').flight ht hg)

/-- At a single binary, derivative orders 0 through 16 of I(τ+u³) at u=0
determine the full centered history. No collision pair, velocity, orientation
or collision is assumed for the competing launch. Both have the same given
positive masses, gravity and total internal energy. -/
theorem from_sixteen (H : MaximalFlight M Q V D f)
    (H' : MaximalFlight M Q' V' D' f')
    (ho : Sundman.ordinary Q) (ho' : Sundman.ordinary Q')
    (he : M.energyOf Q' V'=M.energyOf Q V)
    (hs : τ∈D) (ht : τ∈D') (hb : lengthAt f τ=0)
    (h : Jet 16 (inertiaAt M f) τ (inertiaAt M f') τ) :
    ∃ P Z g, Renamed M Q' V' f' M P Z g ∧ MaximalFlight M P Z D' g ∧
      History M D D' f g := by
  have hk := recordAt H ho hs
  have hl := recordAt H' ho' ht
  obtain ⟨d,j⟩ := (Site.mk H.flight hs hb).sight
  obtain ⟨P,Z,g,hr,hg⟩ := (h.mono (by decide : 4≤16)).relocate j.toSite H' ht hk hl
  have h₂ : Complete M (M.energyOf Q V) D' g :=
    (hr.energy.symm.trans he) ▸ complete (hr.maximal H')
  obtain ⟨w,k⟩ := (Site.mk h₂.toFlight ht hg).sight
  rw [hr.inertia] at h hl
  rcases (h.twin hk hl j k).resolve (complete H) h₂ with hw|⟨hm,hw⟩
  · exact ⟨_,_,_,hr,hr.maximal H',hw.history⟩
  have hj := hr.swap_equal hm
  exact ⟨_,_,_,hj,hj.maximal H',hw.history⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
