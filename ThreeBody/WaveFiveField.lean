module

public import ThreeBody.WaveFiveLo
public import ThreeBody.WaveFiveHi

@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace ThreeBody.Space.Tidal.Shooting.Reduce.Five

def outside : Exterior := ⟨lF,lG⟩

theorem bundleF : (bundle conf lloForce lhiForce).F = lF := by
  apply exact_tile
  decide +kernel

theorem bundleG : (bundle conf lloForce lhiForce).G = lG := by
  apply exact_tile
  decide +kernel

theorem gravity_ok : Outside conf outside :=
  paired conf lloBase lhiBase lloRoot.series lhiRoot.series lloForce lhiForce lF lG
    loBaseEq hiBaseEq loAttempt hiAttempt bundleF bundleG

def rates : Rates := ⟨ltorque,columns lturn lwork lleft lright lbarLeft lbarRight lrange lpace⟩

theorem forceEq : (init conf outside).force = ltorque := by
  apply exact_tile
  decide +kernel

theorem componentTurn : (init conf outside).component .turn = lturn := by
  apply exact_tile
  decide +kernel

theorem componentWork : (init conf outside).component .work = lwork := by
  apply exact_tile
  decide +kernel

theorem componentLeft : (init conf outside).component .left = lleft := by
  apply exact_tile
  decide +kernel

theorem componentRight : (init conf outside).component .right = lright := by
  apply exact_tile
  decide +kernel

theorem componentBarleft : (init conf outside).component .barLeft = lbarLeft := by
  apply exact_tile
  decide +kernel

theorem componentBarright : (init conf outside).component .barRight = lbarRight := by
  apply exact_tile
  decide +kernel

theorem componentRange : (init conf outside).component .range = lrange := by
  apply exact_tile
  decide +kernel

theorem componentPace : (init conf outside).component .pace = lpace := by
  apply exact_tile
  decide +kernel

theorem dynamics : Ready conf rates := by
  refine field conf outside _ _ gravity_ok forceEq ?_
  intro i
  cases i
  · exact componentTurn
  · exact componentWork
  · exact componentLeft
  · exact componentRight
  · exact componentBarleft
  · exact componentBarright
  · exact componentRange
  · exact componentPace

end ThreeBody.Space.Tidal.Shooting.Reduce.Five
