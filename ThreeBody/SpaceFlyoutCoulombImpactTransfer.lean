module

public import ThreeBody.SpaceFlyoutCoulombImpactObservations

/-! # Transferring all seven observables between two launches -/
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

open Ejection (radialSpeed weight)
variable {z₁ z₂ : ℝ}

namespace Matches
variable (mtc : Matches p s q t)
include mtc


lemma symm : Matches q t p s := by
  obtain ⟨z,h,k⟩ := mtc
  exact ⟨z,k,h⟩

lemma size : p s=q t := by
  obtain ⟨_,h,k⟩ := mtc
  exact h.1.symm.trans k.1

lemma rate : deriv p s=deriv q t := by
  obtain ⟨_,h,k⟩ := mtc
  exact (div_left_inj₀ (two_ne_zero' ℝ)).mp (h.2.1.symm.trans k.2.1)

lemma refined (h : Refined s η β δ γ σ (sensor p)) :
    Refined t η β δ γ σ (sensor q) := by
  obtain ⟨z,hz,k⟩ := mtc
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h.unique hz.2.2
  exact k.2.2

lemma pulse (h : Pulse p s η) : Pulse q t η := by
  obtain ⟨z,hz,k⟩ := mtc
  obtain rfl := tendsto_nhds_unique h.2 hz.2.2.residue
  exact ⟨h.1,k.2.2.residue⟩

lemma fingerprint (j : Fingerprint p s M e h ι a) : Fingerprint q t M e h ι a := by
  have he : Refined t (signature M) (2*e+exteriorFit (√(marker M)) (q t)-h/5)
      (measuredSquare h) (rateOf q t (exteriorFit (√(marker M)) (q t)))
      (tidalCoeff (signature M) h (ambient (√(marker M)) (q t) * contrast M a)) (sensor q) := by
    rw [rateOf,←mtc.size,←mtc.rate]
    exact mtc.refined j.trace
  refine ⟨⟨mtc.size ▸ j.fit.positive,j.fit.sharp,he.toDetail,?_⟩,j.bounds,he⟩
  rw [datum,←mtc.rate,←mtc.size]
  exact j.fit.balance

lemma rigid (j : Rigid p s M e h ι a) : Rigid q t M e h ι a := by
  refine ⟨mtc.fingerprint j.toFingerprint,by rw [←mtc.rate]; exact j.moving,
    j.twins,j.extremal,?_⟩
  rw [Decisive,←mtc.size]
  exact j.sign

lemma surplus (h : Surplus p s e z₁) : Surplus q t e z₁ := by
  constructor <;> rw [←mtc.rate]
  · exact h.out
  · rw [←mtc.size]; exact h.fast
  rw [←mtc.size]; exact h.free

omit mtc in
lemma cycle (h : Matches p s (inertiaAt M f) τ) :
    Matches p s (inertiaAt (masses M) (Ejection.Cycle.next f)) τ := by
  rwa [Inertia.cycle_trace]

end Matches

end Impact

end Tidal.LongRange

end ThreeBody.Space
