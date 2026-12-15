module

public import ThreeBody.WaveSevenReadout

/-! # Rejection checks for the order-seven calculation -/
@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
namespace ThreeBody.Space.Tidal.Shooting.Reduce.Seven

open Slow Enclosures

namespace Controls

theorem flip_sign : equal (Jet.rat 1 - ratio lowConf) lhiBase = false := by
  decide +kernel

theorem lose_root : allowed lowConf lloBase 0 lloRes = false := by decide +kernel

theorem swap_forces :
    equal (bundle conf lhiForce lloForce).F lF = false := by decide +kernel

theorem swap_components :
    equal ((init conf outside).component .turn) lwork = false := by decide +kernel

theorem omit_force :
    erased (entries.drop 1) 36 = false := by decide +kernel

theorem fewer_cancellations : exhausted entries 36 = false := by decide +kernel

theorem omit_cost :
    equal (subtotal conf rates part84.poly) ⟨body part84.book,0⟩ = false := by
  decide +kernel

theorem swap_cell :
    equal (Jet.pure (condense part84.poly)) (Jet.pure part83.dense) = false := by
  decide +kernel

theorem alter_row :
    cancel (lloRes + Jet.rat (1/2^512)) = false := by decide +kernel

theorem drop_band :
    equal ⟨⟨lView0T84.series.data.tail⟩,0⟩ lView0T84 = false := by decide +kernel

theorem undercharge :
    ¬tailCost conf (rates.force.error+combined.cost) ≤ 18/10^17 := by decide +kernel

theorem raise_floor :
    within 104 (180361783093/10^17) (180361783186/10^17)
      (impulseBound formula speeds 104 sideways) = false := by decide +kernel

theorem lower_ceiling :
    within 104 (180361783092/10^17) (180361783185/10^17)
      (impulseBound formula speeds 104 sideways) = false := by decide +kernel

theorem use_whole_spin :
    within 104 (180361783092/10^17) (180361783186/10^17)
      (output formula speeds 104 sideways) = false := by decide +kernel

theorem wider_speeds :
    within 104 (180361783092/10^17) (180361783186/10^17)
      (impulseBound formula (.speed (Shift.Probe.pack 104 1 (1+4/10^10)))
        104 sideways) = false := by decide +kernel

theorem coarse_rounding :
    within 44 (180361783092/10^17) (180361783186/10^17)
      (impulseBound formula (.speed (Shift.Probe.pack 44 1 (1+3/10^10)))
        44 (Shift.Probe.pack 44 (-(18031526/10^13)) (-(18031516/10^13)))) = false := by
  decide +kernel

end Controls

end ThreeBody.Space.Tidal.Shooting.Reduce.Seven
