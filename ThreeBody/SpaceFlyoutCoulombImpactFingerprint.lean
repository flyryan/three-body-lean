module

public import ThreeBody.SpaceFlyoutCoulombImpactGeometry

/-! # The observed inertia germ in terms of masses, invariants and one angle -/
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


/-- Consistency of a proposed explanation. The first slot contains the
spectator. a = 3 cos² θ − 1 records the impact geometry. -/
structure Fingerprint (p : ℝ → ℝ) (τ : ℝ) (M : Masses) (e h ι a : ℝ) : Prop where
  fit : Fit p τ (signature M) e h (√(marker M)) ι
  bounds : -1 ≤ a ∧ a ≤ 2
  trace : Refined τ (signature M) (2*e+exteriorFit (√(marker M)) (p τ)-h/5)
    (measuredSquare h) (rateOf p τ (exteriorFit (√(marker M)) (p τ)))
    (tidalCoeff (signature M) h (ambient (√(marker M)) (p τ) * contrast M a)) (sensor p)

lemma Fingerprint.transport (j : Fingerprint p τ M e h ι a) (he : p =ᶠ[𝓝 τ] q) :
    Fingerprint q τ M e h ι a := by
  refine ⟨j.fit.transport he,j.bounds,?_⟩
  rw [rateOf,←he.deriv.eq_of_nhds,←he.eq_of_nhds]
  exact j.trace.convert ((sensor_agrees he).filter_mono nhdsWithin_le_nhds)

theorem Sight.fingerprint (j : Sight M (M.energyOf Q V) D f τ d) (H : MaximalFlight M Q V D f) :
    Fingerprint (inertiaAt M f) τ M (M.energyOf Q V) (internal M (M.energyOf Q V) f τ)
      (spinSquare M Q V) (aspect (jacobi M f τ) d) := by
  refine ⟨direct_fit H j.here j.same,aspect_bounds j.radius_pos j.unit,?_⟩
  have he := j.refined
  rw [j.normalized_tide,finite,exteriorDatum,j.binding_value] at he
  exact he

lemma direct_print (H : MaximalFlight M Q V D f) (ht : τ ∈ D)
    (hz : (f τ).2.1=(f τ).2.2) :
    ∃ h a, Fingerprint (inertiaAt M f) τ M (M.energyOf Q V) h (spinSquare M Q V) a := by
  obtain ⟨_,j⟩ := (Site.mk H.flight ht (collision_gap hz)).sight
  exact ⟨_,_,j.fingerprint H⟩

lemma rotate_print (h : Fingerprint (inertiaAt (masses M) (Ejection.Cycle.next f)) τ N
    ((masses M).energyOf (labels Q) (labels V)) c
    (spinSquare (masses M) (labels Q) (labels V)) b) :
    Fingerprint (inertiaAt M f) τ N (M.energyOf Q V) c (spinSquare M Q V) b := by
  rwa [Inertia.cycle_trace,Ejection.Cycle.energy,spin_cycle] at h

theorem actual_print (H : MaximalFlight M Q V D f) (ht : τ ∈ D) (ha : Excluded M f τ a) :
    ∃ N h b, Listed M N ∧ a=N.m₁ ∧
      Fingerprint (inertiaAt M f) τ N (M.energyOf Q V) h (spinSquare M Q V) b := by
  rcases ha with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩
  · obtain ⟨_,_,he⟩ := direct_print H ht h
    exact ⟨_,_,_,Inertia.self M,rfl,he⟩
  · obtain ⟨_,_,he⟩ := direct_print (cycle_maximal H) ht h
    exact ⟨_,_,_,Or.inr (Or.inl rfl),rfl,rotate_print he⟩
  obtain ⟨_,_,he⟩ := direct_print (cycle_maximal (cycle_maximal H)) ht h
  exact ⟨_,_,_,Or.inr (Or.inr rfl),rfl,rotate_print (rotate_print he)⟩

theorem Fingerprint.other (j : Fingerprint p τ M e h ι a)
    (H : MaximalFlight N Q V D f) (ht : τ ∈ D) (hp : p =ᶠ[𝓝 τ] inertiaAt N f) :
    ∃ K c b, Listed N K ∧ Excluded N f τ K.m₁ ∧
      Fingerprint p τ K (N.energyOf Q V) c (spinSquare N Q V) b := by
  obtain ⟨_,_,_,ha⟩ := (j.fit.sample.pulse.transport hp).point H ht
  obtain ⟨K,_,_,hl,hb,hk⟩ := actual_print H ht ha
  rw [hb] at ha
  exact ⟨K,_,_,hl,ha,hk.transport hp.symm⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
