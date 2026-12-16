module

public import ThreeBody.SpaceFlyoutCoulombImpactFocal

/-! # Reconstruction on both sides of a binary from one matched state -/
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

def Concurrent (M : Masses) (D D' : Set ℝ) (f f' : ℝ → Triple3) (s t : ℝ) : Prop :=
  ∀ u, (s+u ∈ D ↔ t+u ∈ D') ∧ (s+u ∈ D →
    Space.centered M (f (s+u))=Space.centered M (f' (t+u)))

theorem Sight.replay (j : Sight M e D f s d) (k : Sight M e D' f' t d)
    (H : Complete M e D f) (H' : Complete M e D' f')
    (hp : jacobi M f s=jacobi M f' t)
    (hv : deriv (jacobi M f) s=deriv (jacobi M f') t) :
    Concurrent M D D' f f' s t := by
  obtain ⟨z,L⟩ := Flight.follows H.toFlight
  obtain ⟨z',L'⟩ := Flight.follows H'.toFlight
  have hm := j.focus_match k L L' hp hv
  intro u
  have he : s+u ∈ D ↔ t+u ∈ D' := by
    rw [H.exact L,H'.exact L',←focus_live L.run (L.lives j.here),
      ←focus_live L'.run (L'.lives k.here),hm.domain]
  refine ⟨he, fun hu => ?_⟩
  rw [←L.position hu,←L'.position (he.mp hu),←L.run.restart (L.lives j.here),
    ←L'.run.restart (L'.lives k.here),hm.relative]

def lengths (P : Triple3) : ℝ × ℝ × ℝ :=
  (‖P.2.1-P.1‖,‖P.2.2-P.2.1‖,‖P.1-P.2.2‖)

lemma lengths_centered (M : Masses) (P : Triple3) :
    lengths (Space.centered M P) = lengths P := by
  simp [lengths,Space.centered]

lemma lengths_send (O : E ≃ₗᵢ[ℝ] E) (P : Triple3) :
    lengths (send O.toLinearIsometry P) = lengths P := by
  simp only [lengths,send,←map_sub,LinearIsometry.norm_map]

def History (M : Masses) (D D' : Set ℝ) (f f' : ℝ → Triple3) : Prop :=
  D=D' ∧ (∃ O : E ≃ₗᵢ[ℝ] E, ∀ t ∈ D, send O.toLinearIsometry (Space.centered M (f t)) =
    Space.centered M (f' t)) ∧ ∀ t ∈ D, lengths (f t)=lengths (f' t)

lemma Concurrent.history (h : Concurrent M D D' (fun t => send O.toLinearIsometry (f t))
    f' s s) : History M D D' f f' := by
  have H (t : ℝ) := h (t-s)
  simp only [add_sub_cancel] at H
  have hm (t : ℝ) (ht : t ∈ D) := (H t).2 ht
  refine ⟨Set.ext fun t => (H t).1,⟨O,?_⟩,?_⟩
  · intro t ht
    rw [←hm t ht]
    simp [Space.centered,send,Masses.center,map_sub,map_smul,map_add]
  intro t ht
  rw [← lengths_send O (f t),←lengths_centered M,hm t ht,lengths_centered]

end Impact

end Tidal.LongRange

end ThreeBody.Space
