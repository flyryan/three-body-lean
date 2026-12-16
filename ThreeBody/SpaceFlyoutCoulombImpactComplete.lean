module

public import ThreeBody.SpaceFlyoutCoulombImpactWeigh

/-! # Recovering the full lifetime of a centered flight after rotation -/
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

/-- Only extension maximality is needed here. -/
structure Complete (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop
    extends Flight M e D f where
  maximal : ∀ {I : Set ℝ} {g : ℝ → Triple3}, Flight M e I g → EqOn g f D → I ⊆ D

lemma complete (H : MaximalFlight M Q V D f) : Complete M (M.energyOf Q V) D f := by
  refine ⟨H.flight,?_⟩
  intro I g G h
  have he : g =ᶠ[𝓝 0] f := by
    filter_upwards [H.flight.isOpen.mem_nhds H.flight.origin] with u hu
    exact h hu
  exact (H.longest _ _ _ G (he.eq_of_nhds.trans H.position)
    (H.velocity.congr_of_eventuallyEq he)).1

lemma undo (O : E ≃ₗᵢ[ℝ] E) (P : Triple3) :
    send O.symm.toLinearIsometry (send O.toLinearIsometry P)=P := by
  simp [send]

lemma Complete.rotate (H : Complete M e D f) (O : E ≃ₗᵢ[ℝ] E) :
    Complete M e D (fun t => send O.toLinearIsometry (f t)) := by
  refine ⟨Ejection.Frame.flight _ H.toFlight,?_⟩
  intro I g G h
  apply H.maximal (Ejection.Frame.flight O.symm.toLinearIsometry G)
  intro t ht
  simpa only [undo] using congrArg (send O.symm.toLinearIsometry) (h ht)

lemma Complete.exact (H : Complete M e D f) (j : Follows M e D f z) :
    D=lifetime M e z := by
  apply Subset.antisymm j.lives
  exact H.maximal (j.run.flight _ _) (j.eq H.toFlight)

lemma focus_live (j : Run M e z) (ht : t ∈ lifetime M e z) (u : ℝ) :
    u ∈ lifetime M e (focus M e z t) ↔ t+u ∈ lifetime M e z := by
  simpa only [j.forth ht] using! j.live_shift (inverse M e z t) u

lemma focus_seen (j : Follows M e D f z) (ht : t ∈ D) :
    Seen M e (Space.offset M f) t (focus M e z t) := by
  refine ⟨j.run.focused _,Eventually.frequently ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (j.seen t ht)] with u hu
  rw [Space.record,j.run.restart (j.lives ht),add_sub_cancel]
  exact hu

end Impact

end Tidal.LongRange

end ThreeBody.Space
