module

public import ThreeBody.WaveSevenSeal
public import ThreeBody.SpaceFlyoutReduceImpulse
public import ThreeBody.SpaceFlyoutPreciseBox

/-! # A single certified impulse bound for the entire rectangle -/
@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
namespace ThreeBody.Space.Tidal.Shooting.Reduce.Seven

open Slow Enclosures
variable {p k : ℝ}

def speeds : Numerical.Request := .speed (Shift.Probe.pack 104 1 (1+3/10^10))

def sideways : Ball := Shift.Probe.pack 104 (-(18031526/10^13)) (-(18031516/10^13))

theorem enclosure : within 104 (180361783092/10^17) (180361783186/10^17)
    (impulseBound formula speeds 104 sideways) = true := by
  decide +kernel

theorem signal (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10) : Precise.Signal p := by
  refine ⟨hp,hu,?_⟩
  intro k hk
  have ha : conf.speed.Allows p := by
    norm_num [Speed.Allows,conf,lowConf]
    exact ⟨hp,by linarith only [hu]⟩
  have hd : speeds.Matches 104 p k := by
    change Holds 104 (Shift.Probe.pack 104 1 (1+3/10^10)) p
    apply Shift.Probe.pack_ok <;> push_cast <;> assumption
  have hb : Holds 104 sideways k := by
    obtain ⟨hl,hr⟩ := hk
    unfold Precise.launchLow at hl
    unfold Precise.launchHigh at hr
    apply Shift.Probe.pack_ok <;> push_cast <;> assumption
  have he := impulse_report bound hp ha (Precise.zone_small hk) hd (by decide) hb enclosure
  push_cast at he
  rw [abs_le]
  unfold Precise.offset
  constructor <;> linarith only [he.1,he.2]

end ThreeBody.Space.Tidal.Shooting.Reduce.Seven
