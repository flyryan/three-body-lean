module

public import ThreeBody.SpaceFlyoutCoulombOrbitCases

/-! # A same-inertia consequence in ordinary physical coordinates -/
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
/-- Works with an arbitrarily late tail of the physical trace. -/
theorem Reveals.same_record (hr : Reveals M e D f)
    (hg : M.G=N.G) (hm : M.total=N.total)
    (H : MaximalFlight N Q V D' f') (hd : Ici 0 ⊆ D')
    (he : inertiaAt M f =ᶠ[atTop] inertiaAt N f') :
    e=N.energyOf Q V ∧ ∃ P g W W' X Y,
      Choice N f' P g ∧ SamePair M P ∧
      Tendsto (deriv (jacobi M f)) atTop (𝓝 W) ∧
      Tendsto (deriv (jacobi P g)) atTop (𝓝 W') ∧ ‖W‖=‖W'‖ ∧
      Repeats f X ∧ Repeats g Y ∧ ∀ t, ‖X t‖=‖Y t‖ := by
  obtain ⟨W,X,j,hx,h⟩ := hr
  have hx' := (h _ one_pos _ (Sample.exact one_pos .rfl)).2.2
  obtain ⟨_,P,g,W',Y,hg',he',_,_,_,_,hc⟩ := hx' N Q V D' f' H hd (Sample.exact one_pos he)
  obtain ⟨hM,hW,hY⟩ := hc hg hm
  exact ⟨he',P,g,W,W',X,Y,hg'.edge,hM,j.speed,hg'.ray.speed,hW,hx.toRepeats,
    hg'.path.toRepeats,hY⟩

theorem Reveals.ordinary (hr : Reveals M e D f)
    (hg : M.G=N.G) (hm : M.total=N.total)
    (H : MaximalFlight N Q V D f') (hd : Ici 0 ⊆ D)
    (he : EqOn (inertiaAt M f) (inertiaAt N f') D) :
    e=N.energyOf Q V ∧ ∃ P g, Choice N f' P g ∧ SamePair M P := by
  obtain ⟨he',P,g,_,_,_,_,hc,hM,_⟩ := hr.same_record hg hm H hd
    ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => he (hd ht))
  exact ⟨he',P,g,hc,hM⟩

end Echo

end Tidal.LongRange

end ThreeBody.Space
