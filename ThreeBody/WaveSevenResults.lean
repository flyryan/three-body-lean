module

public import ThreeBody.WaveSevenReadout
public import ThreeBody.SpaceFlyoutPreciseOutcomes

/-! # Exact collision count, location of the ties and a single closest approach -/
@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
namespace ThreeBody.Space.Tidal.Shooting.Reduce.Seven

open Slow Enclosures
variable {p k : ℝ}

open Set
open _root_.ThreeBody.Space.Tidal.Shooting.Precise
open _root_.ThreeBody.Space.Tidal.Shooting.Moments (collisionSet)
open _root_.ThreeBody.Space.Tidal.Shooting.Tilt (mass initial)

/-- The two counts are of velocities, with the speed parameter fixed.
The first count is of launches giving an actual contact. The second
counts launches with a tie for the all-future closest approach. -/
theorem counts (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10) :
    (collisionSet (fun _ => p) (-(18031526/10^13)) (-(18031516/10^13))).ncard = 22 ∧
    (twoDates p).ncard = 21 := by
  have h := signal hp hu
  exact ⟨h.count,by rw [h.ties]; exact h.tie_count⟩

/-- Every collision and tie is located by a rational expression in its pass index.
Pass zero is the first positive-time local minimum. -/
theorem settings (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10) :
    collisionSet (fun _ => p) launchLow launchHigh =
      (Curve.constant hp).contact '' Icc 19629 19650 ∧
    (∀ n ∈ Icc 19629 19650,
      |(Curve.constant hp).contact n - estimate n| ≤ 9/10^16) ∧
    (∀ n, Steps.cut (Curve.constant hp) n ∈ zone ↔ n ∈ Icc 19629 19649) ∧
    ∀ n ∈ Icc 19629 19649,
      |Steps.cut (Curve.constant hp) n-splitAt n| ≤ 91/10^17 := by
  have h := signal hp hu
  exact ⟨h.exact_set,fun _ => h.prediction,h.switches,fun _ => h.split⟩

/-- The complete diagram of minimizing passes over the rectangle.
The bounds on pass depth are for twice the square root of separation. -/
theorem diagram (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10)
    (hk : k ∈ Icc (-(18031526/10^13)) (-(18031516/10^13))) :
    (∃ D f τ, MaximalFlight mass initial (Tilt.velocity p k) D f ∧ Diagram k f τ) ∧
    ∀ D f, MaximalFlight mass initial (Tilt.velocity p k) D f → ∃ τ, Diagram k f τ :=
  (signal hp hu).all hk

/-- In this inner strip the closest pass is unique, numbered 19639,
and its physical separation is strictly between 57 and 74 times 10⁻³⁰. -/
theorem closest (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10)
    (hk : |k-(-(18031521/10^13))| ≤ 1/10^16) :
    (∃ D f τ, MaximalFlight mass initial (Tilt.velocity p k) D f ∧ CorePass D f τ) ∧
    ∀ D f, MaximalFlight mass initial (Tilt.velocity p k) D f → ∃ τ, CorePass D f τ :=
  (signal hp hu).physical hk

theorem midpoint :
    ∃ D f τ, MaximalFlight mass initial (Tilt.velocity 1 (-(18031521/10^13))) D f ∧
      CorePass D f τ :=
  ((signal le_rfl (by norm_num)).physical contains_middle).1

end ThreeBody.Space.Tidal.Shooting.Reduce.Seven
