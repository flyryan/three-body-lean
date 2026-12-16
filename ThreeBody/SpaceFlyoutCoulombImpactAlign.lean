module

public import ThreeBody.SpaceFlyoutCoulombImpactGram

/-! # A matched contact Gram matrix yields the entire history -/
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

def rotated (O : E ≃ₗᵢ[ℝ] E) (f : ℝ → Triple3) : ℝ → Triple3 :=
  fun t => send O.toLinearIsometry (f t)

lemma Sight.rotate (j : Sight M e D f t d) (O : E ≃ₗᵢ[ℝ] E) :
    Sight M e D (rotated O f) t (O d) := by
  refine ⟨⟨Ejection.Frame.flight O.toLinearIsometry j.flight,j.here,?_⟩,
    (O.norm_map _).trans j.unit,?_⟩
  · simpa only [rotated,lengthAt,innerRadius,pair,send,←map_sub,LinearIsometry.norm_map]
      using! j.zero
  simp only [rotated,lengthAt,innerRadius,pair,send,←map_sub,LinearIsometry.norm_map,←map_smul]
  exact (O.continuous.tendsto d).comp j.ray

def Picture (M : Masses) (f f' : ℝ → Triple3) (s t : ℝ) (d w : E) : Prop :=
  Gram (jacobi M f s) (deriv (jacobi M f) s) d
    (jacobi M f' t) (deriv (jacobi M f') t) w

theorem Sight.concurrent (j : Sight M e D f s d) (k : Sight M e D' f' t w)
    (H : Complete M e D f) (H' : Complete M e D' f')
    (h : Picture M f f' s t d w) :
    ∃ O : E ≃ₗᵢ[ℝ] E, Concurrent M D D' (rotated O f) f' s t := by
  obtain ⟨O,ho,hv,hd⟩ := Gram.fit h
  have hx : jacobi M (rotated O f) = fun u => O (jacobi M f u) := by
    funext u
    simp [jacobi,Flyout.offset,rotated,pair,send,map_smul,map_sub]
  rw [←hd] at k
  refine ⟨O,(j.rotate O).replay k (H.rotate O) H' ?_ ?_⟩
  · rw [hx]
    exact ho
  rw [hx,←hv]
  exact (Ejection.Frame.one_rate O.toLinearIsometry
    (Ejection.spectator_diff j.law j.separate).hasDerivAt).deriv

theorem Sight.history (j : Sight M e D f s d) (k : Sight M e D' f' s w)
    (H : Complete M e D f) (H' : Complete M e D' f')
    (h : Picture M f f' s s d w) : History M D D' f f' := by
  obtain ⟨O,hO⟩ := j.concurrent k H H' h
  exact Concurrent.history (O:=O) hO

end Impact

end Tidal.LongRange

end ThreeBody.Space
