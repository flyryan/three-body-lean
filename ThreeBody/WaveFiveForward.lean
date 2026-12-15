module

public import ThreeBody.WaveFiveBoxes
public import ThreeBody.SpaceFlyoutReduceForward

/-! # A strictly positive final spin throughout the upper rectangle -/
@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
namespace ThreeBody.Space.Tidal.Shooting.Reduce.Five

open Slow Enclosures
variable {p k : ℝ}

def upperInput : Ball := Shift.Probe.pack 80 (-(18031526/10^13)) (-(18031516/10^13))

theorem forward : within 80 (46283/10^14) (46844/10^14)
    (output formula starting 80 upperInput) = true := by decide +kernel

theorem raised (hl : -(18031526/10^13) ≤ k) (hk : k ≤ -(18031516/10^13)) :
    46283/10^14 < target 1 k ∧ target 1 k < 46844/10^14 := by
  have hp : conf.speed.Allows 1 := by norm_num [Speed.Allows,conf]
  have hd : starting.Matches 80 1 k := by
    change Holds 80 (point 80 1) 1
    simpa using point_ok 80 1
  have hb : Holds 80 upperInput k := by
    apply Shift.Probe.pack_ok <;> push_cast <;> assumption
  have hs : |k| ≤ 1/100000 := by
    rw [abs_le]
    constructor <;> linarith only [hl,hk]
  have h := report_ok bound le_rfl hp hs hd (by decide) hb forward
  push_cast at h
  exact h

theorem raised_box (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10)
    (hl : -(18031526/10^13) ≤ k) (hk : k ≤ -(18031516/10^13)) :
    4622/10^13 < target p k ∧ target p k < 4691/10^13 := by
  have hs : |k| ≤ 1/100 := by
    rw [abs_le]
    constructor <;> linarith only [hl,hk]
  have h := secant (δ:=1/10^10) hp le_rfl hs hs
    (by rw [sub_self,abs_zero];norm_num)
    (by rw [abs_le];constructor <;>linarith only [hp,hu])
  rw [sub_self,sub_zero] at h
  have ht : |target p k-target 1 k| ≤ 1/10^10/160 := by
    exact h.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith only [slope_floor (min p 1)]))
  obtain ⟨h₁,h₂⟩ := raised hl hk
  constructor <;> linarith only [h₁,h₂,(abs_le.mp ht).1,(abs_le.mp ht).2]

end ThreeBody.Space.Tidal.Shooting.Reduce.Five
