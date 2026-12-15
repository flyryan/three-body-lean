module

public import ThreeBody.SpaceFlyoutCoulombTwoTriangles
public import ThreeBody.SpatialEscapeEquality
public import ThreeBody.SpatialPassageFirst
public import ThreeBody.SpatialPassageSecond

/-! # Examples for energy and waveform identification -/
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

def Identified (M : Masses) (e : ℝ) (f : ℝ → Triple3) :=
  ∀ h > 0, ∀ p, Agree h p (inertiaAt M f) →
    ¬ Level h p ∧ (∀ y, Energy h p y ↔ y=e) ∧
    ∃ X, Repeats f X ∧ ∀ q, PeriodicFit h p q ↔ q = wave M X

lemma identified {lo hi : ℝ} (m : Passage.Measured M r lo hi Q V f) :
    Identified M (M.energyOf Q V) f :=
  fun _ hh _ ha => measured m hh ha

theorem contact (H : MaximalFlight M Q V D f) (ho : Outcome D f) (hc : Contacts f) :
    Identified M (M.energyOf Q V) f := by
  have hd : Ici 0 ⊆ D := by
    obtain ⟨T,_,_,ht,_⟩ := ho.1
    exact fun u hu => H.flight.interval.Icc_subset H.flight.origin
      (ht (show T ≤ max T u from le_max_left _ _)) ⟨hu,le_max_right _ _⟩
  have hn : ¬ ∃ r > 0, Tendsto (lengthAt f) atTop (𝓝 r) := by
    rintro ⟨_,hr,hh⟩
    exact hc.excludes (hh.eventually (lt_mem_nhds hr))
  exact fun _ hh _ ha => launch H hd ho hn hh ha

open Endpoint.LimitCase in
/-- A concrete closed example through recurrent collisions. -/
theorem exact_contact :
    ∃ D f, MaximalFlight system positions velocities D f ∧ Outcome D f ∧ Contacts f ∧
      Identified system (-(35/176)) f := by
  obtain ⟨D,f,H,ho,_,v,_,hg⟩ := release
  have hc : Contacts f := by
    intro ht
    obtain ⟨T,hT⟩ := eventually_atTop.1 ht
    obtain ⟨u,hu,he⟩ := hg (max T (1/v)) (le_max_right _ _)
    exact hT u ((le_max_left _ _).trans hu.1.le) (by
      change ‖(f u).2.2-(f u).2.1‖ = 0
      rw [he,sub_self,norm_zero])
  exact ⟨D,f,H,ho,hc,Endpoint.LimitCase.energy ▸ contact H ho hc⟩

open Newton.Family (Box9)

theorem first (cert : Newton.Radix.Ledger Newton.Radix.release Newton.Burrau.terminal)
    (hp : Box9 (1/2^1200) Q Seven.initial) (hv : Box9 (1/2^1200) V 0) :
    ∃! f, Passage.Measured Seven.masses (1/2500) 4 19 Q V f ∧
      Identified Seven.masses (Seven.masses.energyOf Q V) f := by
  obtain ⟨f,hf,hu⟩ := Passage.first_triangle cert hp hv
  exact ⟨f,⟨hf,identified hf⟩,fun _ h => hu _ h.1⟩

open Newton.Pythagoras in
theorem second (cert : Route firstBox finalBox) (hp : Perturbed Q V) :
    ∃! f, Passage.Measured system (1/1000) 5 50 Q V f ∧
      Identified system (system.energyOf Q V) f := by
  obtain ⟨f,hf,hu⟩ := Passage.second_triangle cert hp
  exact ⟨f,⟨hf,identified hf⟩,fun _ h => hu _ h.1⟩

end Echo

end Tidal.LongRange

end ThreeBody.Space
