module

public import ThreeBody.SpatialTimingSums

/-! # The share of the first 49 units spent in close encounters -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

open MeasureTheory

variable {F : ℝ → Triple3} {arr τ dep : Fin 27 → ℝ}

/-- All quantities refer to durations in ordinary physical time. -/
structure Durations (F : ℝ → Triple3) : Prop where
  before12 : NearTicks (duration F 0 12) 12144905753295148504079007408944439 14
  before24 : NearTicks (duration F 0 24) 24600281350503520694270490654046503 26
  before49 : NearTicks (duration F 0 49) totalTicks 54
  firstPair : NearTicks (volume.real (band F 0 49 .ac)) 31338199546985701201752084087395922 30
  secondPair : NearTicks (volume.real (band F 0 49 .bc)) 21021029255038548407926683210834649 24
  percent : 100*duration F 0 49/49 ∈ Ioo (10.68555:ℝ) 10.68556

theorem share (h : NearTicks (duration F 0 49) totalTicks 54) :
    100*duration F 0 49/49 ∈ Ioo (10.68555:ℝ) 10.68556 := by
  rw [NearTicks,abs_lt] at h
  norm_num [totalTicks] at h
  constructor <;> linarith only [h.1,h.2]

theorem durations (hp : Surface.Profile F 0 49 twentySeven clock49 arr τ dep) :
    Durations F := by
  have h : NearTicks (duration F 0 49) totalTicks 54 := by
    simpa [NearTicks] using clock_bound hp
  refine ⟨?_,?_,h,?_,?_,share h⟩
  · have he := until_eq hp (by norm_num : ((12:ℚ):ℝ) ≤ 49) stops12
    push_cast at he
    rw [duration,he]
    exact enclose hp total12
  · have he := until_eq hp (by norm_num : ((24:ℚ):ℝ) ≤ 49) stops24
    push_cast at he
    rw [duration,he]
    exact enclose hp total24
  · rw [band_eq hp .ac]
    exact enclose hp totalAC
  rw [band_eq hp .bc]
  exact enclose hp totalBC

end Newton.Extended

end ThreeBody.Space
