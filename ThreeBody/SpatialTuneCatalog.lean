module

public import ThreeBody.SpatialTuneClosest

/-! # All pair minima and collisions in physical time for every trial -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Curve
variable {φ : ℝ → ℝ} (H : Curve φ) {n m : ℕ}
include H

/-- The catalog refers to ordinary physical time. The solution at a contact
uses the regularized extension specified by MaximalFlight. -/
structure Catalog (k : ℝ) (D : Set ℝ) (f : ℝ → Triple3) (τ : ℕ → ℝ) : Prop where
  launch : MaximalFlight mass initial (Tilt.velocity (φ k) k) D f
  motion : ∀ t ≥ 0, t ∈ D ∧ 498 ≤ separation (f t) ∧ lengthAt f t ≤ 11/10 ∧
    500+49/50*φ k*t ≤ ‖jacobi mass f t‖
  newton : ∀ t ≥ 0, Sundman.ordinary (f t) →
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (mass.accel (f t)) t
  ordered : StrictMono τ
  dates : ∀ n : ℕ, τ n ∈ Icc (((n:ℝ)+1)/4) (6*((n:ℝ)+1))
  passes : ∀ t > 0, IsLocalMin (lengthAt f) t ↔ ∃ n, t = τ n
  strict : ∀ n, RadialPhase.Low (lengthAt f) (τ n)
  depths : ∀ n, 246/1000*(k-H.contact n)^2 ≤ lengthAt f (τ n) ∧
    lengthAt f (τ n) ≤ 254/1000*(k-H.contact n)^2
  contact : ∀ t ≥ 0, ¬ Sundman.ordinary (f t) ↔ ∃ n, t = τ n ∧ k = H.contact n
  closest : let r := sInf (lengthAt f '' Ici 0)
            246/1000*(H.margin k)^2 ≤ r ∧ r ≤ 254/1000*(H.margin k)^2
  uniform : (∃ a > 0, ∀ t ≥ 0, a ≤ lengthAt f t) ↔ k ∉ H.spectrum
  late : let d := liminf (lengthAt f) atTop
         (Average.minima f).NeBot ∧ Tendsto (lengthAt f) (Average.minima f) (𝓝 d) ∧
           2468/10000*(k-H.tuned)^2 ≤ d ∧ d ≤ 2532/10000*(k-H.tuned)^2
  eventual : Floor f ↔ k ≠ H.tuned

lemma catalog (F : Sweep (φ k) k) : H.Catalog k F.D F.f F.date := by
  refine ⟨F.trial.run,fun _ ht => F.duration ht,?_,F.dates,F.date_range,fun _ ht =>
    F.all_dates ht,F.physical_low,H.pass F,?_,H.all_time F,H.positive_gap F,
    F.trial.detuning H.aims (H.shift F.trial.small H.result.1),?_⟩
  · intro t ht h
    exact ⟨((F.trial.physical ht).regular h).2.1.hasDerivAt,
      ((F.trial.physical ht).regular h).2.2⟩
  · intro t ht
    rw [F.collisions ht]
    apply exists_congr
    intro n
    rw [←F.measure_eq,H.hits F.trial.small]
  rw [←not_iff_not,not_not,←F.trial.selected_iff]
  refine ⟨fun h => ?_,by rintro rfl;exact H.aims⟩
  exact H.only.mp h

end Curve

end Tidal.Shooting.Slow

end ThreeBody.Space
