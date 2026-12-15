module

public import ThreeBody.SpatialNoiseRisk
public import ThreeBody.SpatialForecastDecision
public import ThreeBody.WaveSevenUse
public import ThreeBody.WaveSevenControls

/-! # Near misses and exact collisions on the certified launch interval -/
@[expose] public section
namespace ThreeBody.Space.Tidal.Shooting.Noise

/-- For a uniform sideways velocity in the launch interval, at each of the
specified speeds. The perturbation and sharpness clauses concern changes
to the realized velocities, without changing the sampling law. -/
theorem all_speeds {p : ℝ} (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10) : Risk p :=
  from_signal (Reduce.Seven.signal hp hu)

end ThreeBody.Space.Tidal.Shooting.Noise

namespace ThreeBody.Space.Tidal.Shooting.Precise.Duel

open _root_.ThreeBody.Space.Tidal.Shooting.Steps
open Tilt (mass initial)
open ThreeBody.Release
open Set

variable {p k : ℝ} {D : Set ℝ} {f : ℝ → Triple3}

theorem at_reading (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10) : Change p :=
  complete (Reduce.Seven.signal hp hu)

theorem endpoints (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10) (n : ℕ) :
    ∃ k ∈ ({reading-2/10^15,reading+2/10^15} : Set ℝ), k ∈ band ∧
    ∃ D f τ, MaximalFlight mass initial (Tilt.velocity p k) D f ∧
      Answer (cut (Slow.Curve.constant hp) 19639) k D f τ ∧ ¬Hit f (τ n) :=
  cannot_choose (Reduce.Seven.signal hp hu) n

theorem clock (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10) (hk : k ∈ zone)
    (h : MaximalFlight mass initial (Tilt.velocity p k) D f) :
    (∃ t, Hit f t) ∧ ∀ t, Hit f t → t ∈ Ioo (308339458/10000) (308669339/10000) :=
  range (Reduce.Seven.signal hp hu) hk h

theorem exact_center (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10)
    (h : MaximalFlight mass initial (Tilt.velocity p middle) D f) :
    minimum f ∈ Ioo (58/10^30) (73/10^30) :=
  center_size (Reduce.Seven.signal hp hu) h

end ThreeBody.Space.Tidal.Shooting.Precise.Duel
