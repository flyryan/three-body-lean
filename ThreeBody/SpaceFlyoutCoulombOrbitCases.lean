module

public import ThreeBody.SpaceFlyoutCoulombOrbitIdentify
public import ThreeBody.SpaceFlyoutCoulombEchoCases

/-! # Three examples determining masses and limiting orbital data -/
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
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
open Detection (rho innerRadius outerRadius positive_gravity)
open BoundedPair (binding binding_pos)
variable {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {W' : E}

open Ejection.Cycle (masses)
open Inertia (Reading Fate Mode Report Listed Named Shows Facts Pace Distances)
local notation "rot" => Ejection.Cycle.next
variable {m : Mode} {Q' V' : Triple3} {U' : E}

open BinaryEnd (Prediction RadiusLaw Decode)
open Inertia (BoundMark DriftMark marker UnboundedTrace)
variable {δ' θ' : ℝ}
theorem mass_recovery {lo hi : ℝ} (m : Passage.Measured M r lo hi Q V f)
    (h : Dominant M) : Reveals M (M.energyOf Q V) univ f :=
  reveal m.maximal (subset_univ _) (outcome_of_ring m.scattering.escape.hyperbolic)
    (fun _ hh _ ha => (measured m hh ha).1) h

lemma burrau_dominant : Dominant Seven.masses := by
  rw [Dominant,mass_combo]
  norm_num [Seven.masses]

lemma second_dominant : Dominant Newton.Pythagoras.system := by
  rw [Dominant,mass_combo]
  norm_num [Newton.Pythagoras.system]

open Newton.Family (Box9)

theorem first_masses (cert : Newton.Radix.Ledger Newton.Radix.release Newton.Burrau.terminal)
    (hp : Box9 (1/2^1200) Q Seven.initial) (hv : Box9 (1/2^1200) V 0) :
    ∃! f, Passage.Measured Seven.masses (1/2500) 4 19 Q V f ∧
      Reveals Seven.masses (Seven.masses.energyOf Q V) univ f := by
  obtain ⟨f,hf,hu⟩ := Passage.first_triangle cert hp hv
  exact ⟨f,⟨hf,mass_recovery hf burrau_dominant⟩,fun _ h => hu _ h.1⟩

open Newton.Pythagoras in
theorem second_masses (cert : Route firstBox finalBox) (hp : Perturbed Q V) :
    ∃! f, Passage.Measured system (1/1000) 5 50 Q V f ∧
      Reveals system (system.energyOf Q V) univ f := by
  obtain ⟨f,hf,hu⟩ := Passage.second_triangle cert hp
  exact ⟨f,⟨hf,mass_recovery hf second_dominant⟩,fun _ h => hu _ h.1⟩

open Endpoint.LimitCase in
/-- An unconditional example with infinitely many actual impacts. -/
theorem recurrent_masses :
    ∃ D f, MaximalFlight system positions velocities D f ∧ Outcome D f ∧ Contacts f ∧
      Reveals system (-(35/176)) D f := by
  obtain ⟨D,f,H,ho,hc,_⟩ := exact_contact
  have hd : Ici 0 ⊆ D := by
    obtain ⟨T,_,_,ht,_⟩ := ho.1
    exact fun u hu => H.flight.interval.Icc_subset H.flight.origin
      (ht (show T ≤ max T u from le_max_left _ _)) ⟨hu,le_max_right _ _⟩
  have hh : Dominant system := by
    rw [Dominant,mass_combo]
    norm_num [system]
  have hx := reveal H hd ho (fun _ he _ ha => (contact H ho hc _ he _ ha).1) hh
  rw [Endpoint.LimitCase.energy] at hx
  exact ⟨D,f,H,ho,hc,hx⟩

end Echo

end Tidal.LongRange

end ThreeBody.Space
