module

public import ThreeBody.SpaceFlyoutCoulombImpactIncline

/-! # Matching a single binary pair without a supplied label -/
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

lemma Renamed.energy (h : Renamed N Q' V' f' M Q V f) :
    N.energyOf Q' V'=M.energyOf Q V := by
  have hi {K : Masses} {P Z : Triple3} {g : ℝ → Triple3}
      (hc : Cycled N Q' V' f' K P Z g) : N.energyOf Q' V'=K.energyOf P Z := by
    rcases hc with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · rfl
    · rw [Ejection.Cycle.energy]
    rw [Ejection.Cycle.energy,Ejection.Cycle.energy]
  rcases h with h|h
  · exact hi h
  exact (hi h).trans (Congruence.Transpose.energy M Q V)

theorem Excluded.present (j : Excluded M f t M.m₁) (Q V : Triple3) :
    ∃ P Z g, Renamed M Q V f M P Z g ∧ lengthAt g t=0 := by
  rcases j with ⟨hu,_⟩|⟨hu,hv⟩|⟨hu,hv⟩
  · exact ⟨Q,V,f,.inl (.inl ⟨rfl,rfl,rfl,rfl⟩),collision_gap hu⟩
  · have he : reverse M=masses M := masses_eq rfl hv rfl hv.symm
    exact ⟨Relabel.flip (labels Q),Relabel.flip (labels V),swap (rot f),
      .inr (.inr (.inl ⟨he,rfl,rfl,rfl⟩)),collision_gap hu.symm⟩
  have he : reverse M=masses (masses M) := masses_eq rfl hv hv.symm rfl
  exact ⟨Relabel.flip (labels (labels Q)),Relabel.flip (labels (labels V)),swap (rot (rot f)),
    .inr (.inr (.inr ⟨he,rfl,rfl,rfl⟩)),collision_gap hu.symm⟩

theorem Matches.relocate (h : Matches (inertiaAt M f) s (inertiaAt M f') t)
    (j : Site M e D f s) (H' : MaximalFlight M Q' V' D' f') (ht : t∈D') :
    ∃ P Z g, Renamed M Q' V' f' M P Z g ∧ lengthAt g t=0 := by
  have hp : Pulse (inertiaAt M f) s (signature M) := by
    obtain ⟨d,k⟩ := j.sight
    exact ⟨sig_pos M,k.refined.residue⟩
  have hh := ((h.pulse hp).true_mass H' ht M.m₁).mpr ⟨M,Or.inl rfl,rfl,rfl⟩
  exact hh.present Q' V'

end Impact

end Tidal.LongRange

end ThreeBody.Space
