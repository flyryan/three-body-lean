module

public import ThreeBody.WaveSevenExample

/-! # A velocity measurement with two possible closest passes -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Precise.Duel

open Slow _root_.ThreeBody.Space.Tidal.Shooting.Steps
open Lookup Reduce.Seven
open Tilt (mass initial)
open Tidal.BoundedPair (lengthAt)

variable {p k : ℝ} {D : Set ℝ} {f : ℝ → Triple3}

/-- A nominal reading whose uncertainty covers a change of closest pass. -/
def reading : ℝ := -(1803152107/10^15)
def band := Icc (reading - 2/10^15) (reading + 2/10^15)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
theorem two :
    check (-(1803152107/10^15)) (2/10^15) (102/10^30) (170/10^30)
      [19639,19640] = true := by decide +kernel

theorem bounds (hk : k ∈ band) :
    |k-((-(1803152107/10^15):ℚ):ℝ)| ≤ ((2/10^15:ℚ):ℝ) := by
  unfold band reading at hk
  rw [abs_le]
  push_cast
  constructor <;> linarith only [hk.1,hk.2]

/-- The crossover is strictly between the two endpoints of the reading. -/
theorem inside (H : Signal p) :
    cut (Curve.constant H.one) 19639 ∈ Ioo (reading-11/10^16) (reading+8/10^16) := by
  obtain ⟨hl,hr⟩ := abs_le.mp (H.split (n:=19639) (by constructor <;> decide))
  norm_num [splitAt,estimate,reserve,cruise,center,offset,margin] at hl hr
  unfold reading
  constructor <;> linarith only [hl,hr]

end Tidal.Shooting.Precise.Duel

end ThreeBody.Space
