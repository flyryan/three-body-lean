module

public import ThreeBody.WaveFiveSeal
public import ThreeBody.SpaceFlyoutReduceLaunch

@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace ThreeBody.Space.Tidal.Shooting.Reduce.Five

open Enclosures
def starting : Numerical.Request := .speed (point 80 1)

theorem narrow : within 80 (-(18036201/10^13)) (-(18036154/10^13))
    (trial formula starting 80 2) = true := by decide +kernel

theorem threshold {k : ℝ} (s : Slow.selects 1 k) :
    -(18036201/10^13) < k ∧ k < -(18036154/10^13) := by
  have hp : conf.speed.Allows 1 := by norm_num [Speed.Allows, conf]
  have hd : starting.Matches 80 1 k := by
    change Holds 80 (point 80 1) 1
    simpa using point_ok 80 1
  have h := enclose bound hp s hd (by decide) narrow
  push_cast at h
  exact h

theorem unique_velocity :
    ∃! k : ℝ, Slow.selects 1 k ∧ -(18036201/10^13) < k ∧ k < -(18036154/10^13) := by
  let g := Slow.Curve.constant (p:=1) le_rfl
  exact ⟨g.tuned,⟨g.aims, threshold g.aims⟩,fun _ h => g.only.mp h.1⟩

end ThreeBody.Space.Tidal.Shooting.Reduce.Five
