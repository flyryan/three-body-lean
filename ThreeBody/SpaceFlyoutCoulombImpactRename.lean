module

public import ThreeBody.SpaceFlyoutCoulombImpactResolve

/-! # One permutation acts on all three masses, positions, velocities and histories -/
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

def Cycled (N : Masses) (P Z : Triple3) (g : ℝ → Triple3)
    (M : Masses) (Q V : Triple3) (f : ℝ → Triple3) : Prop :=
  (M=N ∧ Q=P ∧ V=Z ∧ f=g) ∨
  (M=masses N ∧ Q=labels P ∧ V=labels Z ∧ f=rot g) ∨
  (M=masses (masses N) ∧ Q=labels (labels P) ∧ V=labels (labels Z) ∧ f=rot (rot g))

def Renamed (N : Masses) (P Z : Triple3) (g : ℝ → Triple3)
    (M : Masses) (Q V : Triple3) (f : ℝ → Triple3) : Prop :=
  Cycled N P Z g M Q V f ∨
  Cycled N P Z g (reverse M) (Relabel.flip Q) (Relabel.flip V) (swap f)

lemma Cycled.maximal (h : Cycled N Q' V' f' M Q V f)
    (H : MaximalFlight N Q' V' D f') : MaximalFlight M Q V D f := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact H
  · exact cycle_maximal H
  exact cycle_maximal (cycle_maximal H)

lemma Renamed.maximal (h : Renamed N Q' V' f' M Q V f)
    (H : MaximalFlight N Q' V' D f') : MaximalFlight M Q V D f := by
  rcases h with h|h
  · exact h.maximal H
  exact Congruence.Transpose.maximal (h.maximal H)

lemma Renamed.transpose (h : Renamed N Q' V' f' M Q V f) :
    Renamed N Q' V' f' (reverse M) (Relabel.flip Q) (Relabel.flip V) (swap f) :=
  Or.symm h

lemma Renamed.swap_equal (h : Renamed N Q' V' f' M Q V f) (hm : M.m₂=M.m₃) :
    Renamed N Q' V' f' M (Relabel.flip Q) (Relabel.flip V) (swap f) := by
  simpa only [symmetric_eq hm] using h.transpose

lemma Renamed.inertia (h : Renamed N Q' V' f' M Q V f) : inertiaAt N f'=inertiaAt M f := by
  have hi {K : Masses} {P Z : Triple3} {g : ℝ → Triple3}
      (hc : Cycled N Q' V' f' K P Z g) : inertiaAt N f'=inertiaAt K g := by
    rcases hc with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · rfl
    · exact funext fun t => (Ejection.Cycle.spread _ _).symm
    exact funext fun t => ((Ejection.Cycle.spread _ _).trans (Ejection.Cycle.spread _ _)).symm
  rcases h with h|h
  · exact hi h
  exact (hi h).trans (swap_inertia M f)

end Impact

end Tidal.LongRange

end ThreeBody.Space
