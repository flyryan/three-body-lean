module

public import ThreeBody.WaveFiveForward
public import ThreeBody.SpaceFlyoutMomentsForecast

/-! # The date and size of the closest pass throughout the upper rectangle -/
@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
namespace ThreeBody.Space.Tidal.Shooting.Reduce.Five

open Slow Enclosures
variable {p k : ℝ}

open _root_.ThreeBody.Space.Tidal.Shooting.Tilt (mass initial)
open _root_.ThreeBody.Space.Tidal.Shooting.Steps (Hit minimum)
open _root_.ThreeBody.Space.Tidal.BoundedPair (lengthAt)
open Filter

theorem band (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10)
    (hl : -(18031526/10^13) ≤ k) (hk : k ≤ -(18031516/10^13)) :
    Moments.Band (Curve.constant hp) k := by
  obtain ⟨ha,hb⟩ := range_nearby hp hu
  refine ⟨hu.trans (by norm_num),raised_box hp hu hl hk,?_⟩
  constructor <;> linarith only [hl,hk,ha,hb]

/-- Uniform over real data in the rectangle. Counts use zero-based indices. -/
theorem forecast (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10)
    (hl : -(18031526/10^13) ≤ k) (hk : k ≤ -(18031516/10^13)) :
    (∃ D f, MaximalFlight mass initial (Tilt.velocity p k) D f ∧
      Moments.Forecast (Curve.constant hp) k D f) ∧
    ∀ D f, MaximalFlight mass initial (Tilt.velocity p k) D f →
      Moments.Forecast (Curve.constant hp) k D f :=
  (band hp hu hl hk).universal

/-- A fixed rational launch whose all-time minimum is much smaller
than the limiting lower envelope. The inequality allows a zero minimum. -/
theorem deep :
    ∃ D f, MaximalFlight mass initial (Tilt.velocity 1 (-(18031521/10^13))) D f ∧
      (∃ t, Hit f t) ∧ (∀ t, Hit f t → 30729 < t ∧ t < 30978) ∧
      minimum f < 1601/10^31 ∧
      325000000 * minimum f < liminf (lengthAt f) atTop := by
  obtain ⟨D,f,h,h'⟩ := (forecast (p:=1) (k:=-(18031521/10^13))
    le_rfl (by norm_num) (by norm_num) (by norm_num)).1
  exact ⟨D,f,h,h'.attained,h'.time,h'.closest,h'.ratio⟩

end ThreeBody.Space.Tidal.Shooting.Reduce.Five
