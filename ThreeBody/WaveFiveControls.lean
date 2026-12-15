module

public import ThreeBody.WaveFiveBoxes

/-! # Deliberately damaged numerical claims rejected by kernel reduction -/
@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace ThreeBody.Space.Tidal.Shooting.Reduce.Five.Controls

theorem signs : equal (Jet.rat 1 - ratio conf) lhiBase = false := by decide +kernel

theorem root_zero : allowed conf lloBase 0 lloRes = false := by decide +kernel

theorem root_negative : allowed conf lhiBase (-lhiRoot).series lhiRes = false := by
  decide +kernel

theorem crosswired : equal (bundle conf lhiForce lloForce).F lF = false := by
  decide +kernel

theorem derivative : equal ((init conf outside).component .turn) lwork = false := by
  decide +kernel

theorem lost_correction :
    equal (ltorque + combine cols) lrem = false := by decide +kernel

theorem truncated :
    equal ⟨⟨lpoly.series.data.tail⟩,lpoly.error⟩ lpoly = false := by decide +kernel

theorem damaged : cancel (lloRes + Jet.rat (1/2^512)) = false := by decide +kernel

theorem corrupt_projection :
    equal (Jet.pure (condense lpoly.series)) (lcompress + Jet.rat (1/2^512)) = false := by
  decide +kernel

theorem insufficient_price : ¬tailCost conf lrem.error ≤ 22/10^13 := by decide +kernel

theorem too_few : within 80 (-(18036201/10^13)) (-(18036154/10^13))
    (trial formula starting 80 1) = false := by decide +kernel

theorem too_narrow : within 80 (-(18036200/10^13)) (-(18036154/10^13))
    (trial formula starting 80 2) = false := by decide +kernel

end ThreeBody.Space.Tidal.Shooting.Reduce.Five.Controls
