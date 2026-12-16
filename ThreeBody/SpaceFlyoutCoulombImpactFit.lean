module

public import ThreeBody.SpaceFlyoutCoulombImpactReadEnergy
public import ThreeBody.SpaceFlyoutCoulombImpactLabelsThree

/-! # All invariants that can be extracted through the first odd term -/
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
/-- One system of scalar equations. h is the signed internal energy and
ω is the square root of the exterior mass parameter. -/
structure Fit (p : ℝ → ℝ) (τ η e h ω ι : ℝ) : Prop where
  positive : 0 < p τ
  sharp : 0 < η
  detail : Detail τ η (2*e+exteriorFit ω (p τ)-h/5) (measuredSquare h)
    (rateOf p τ (exteriorFit ω (p τ))) (sensor p)
  balance : datum p τ (2*e+exteriorFit ω (p τ)-h/5) = prediction e ω ι (p τ)

lemma Fit.sample (j : Fit p τ η e h ω ι) : Sample p τ η e ω ι :=
  ⟨j.positive,j.sharp,_,j.detail.toFeatures,j.balance⟩

lemma Fit.transport (j : Fit p τ η e h ω ι) (he : p =ᶠ[𝓝 τ] q) :
    Fit q τ η e h ω ι := by
  have hx := he.eq_of_nhds
  have hd := he.deriv.eq_of_nhds
  refine ⟨hx ▸ j.positive,j.sharp,?_,?_⟩
  · rw [←hx,rateOf,←hd,←hx]
    exact j.detail.convert ((sensor_agrees he).filter_mono nhdsWithin_le_nhds)
  rw [datum,←hd,←hx]
  exact j.balance

lemma direct_fit (H : MaximalFlight M Q V D f) (ht : τ ∈ D)
    (hz : (f τ).2.1=(f τ).2.2) :
    Fit (inertiaAt M f) τ (signature M) (M.energyOf Q V)
      (internal M (M.energyOf Q V) f τ) (√(marker M)) (spinSquare M Q V) := by
  have j := Site.mk H.flight ht (collision_gap hz)
  have he := j.scalar_balance H.flight.origin (regular_start H)
  rw [H.position,H.velocity.deriv] at he
  refine ⟨j.law.apart,sig_pos M,?_,?_⟩
  · rw [←j.binding_value]
    exact j.detail
  rw [←j.binding_value]
  exact he

lemma rotate_fit (h : Fit (inertiaAt (masses M) (Ejection.Cycle.next f)) τ η
    ((masses M).energyOf (labels Q) (labels V)) a ω
    (spinSquare (masses M) (labels Q) (labels V))) :
    Fit (inertiaAt M f) τ η (M.energyOf Q V) a ω (spinSquare M Q V) := by
  rwa [Inertia.cycle_trace,Ejection.Cycle.energy,spin_cycle] at h

lemma actual_fit (H : MaximalFlight M Q V D f) (ht : τ ∈ D) (ha : Excluded M f τ a) :
    ∃ η h ω, Slot M η ω a ∧
      Fit (inertiaAt M f) τ η (M.energyOf Q V) h ω (spinSquare M Q V) := by
  rcases ha with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩
  · exact ⟨_,_,_,⟨M,Inertia.self M,rfl,rfl,rfl⟩,direct_fit H ht h⟩
  · exact ⟨_,_,_,⟨masses M,Or.inr (Or.inl rfl),rfl,rfl,rfl⟩,
      rotate_fit (direct_fit (cycle_maximal H) ht h)⟩
  exact ⟨_,_,_,⟨masses (masses M),Or.inr (Or.inr rfl),rfl,rfl,rfl⟩,
    rotate_fit (rotate_fit (direct_fit (cycle_maximal (cycle_maximal H)) ht h))⟩

theorem Pulse.fit (H : MaximalFlight M Q V D f) (ht : τ ∈ D) (j : Pulse (inertiaAt M f) τ η) :
    ∃ h ω a, Slot M η ω a ∧ Excluded M f τ a ∧
      Fit (inertiaAt M f) τ η (M.energyOf Q V) h ω (spinSquare M Q V) := by
  obtain ⟨N,_,_,ha⟩ := j.point H ht
  obtain ⟨_,h,ω,hk,hf⟩ := actual_fit H ht ha
  obtain rfl := tendsto_nhds_unique j.2 hf.sample.pulse.2
  exact ⟨h,ω,_,hk,ha,hf⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
