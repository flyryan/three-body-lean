module

public import ThreeBody.WaveSevenInput

@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace ThreeBody.Space.Tidal.Shooting.Reduce.Seven

theorem hiBaseEq : Jet.rat 1 + ratio lowConf = lhiBase := by
  apply exact_tile
  decide +kernel

theorem hiNormEq : normSix lowConf lhiBase = lhiNorm := by
  apply exact_tile
  decide +kernel

theorem hiSquareEq : sqr lowConf (Jet.pure lhiRoot.series) = lhiSq := by
  apply exact_tile
  decide +kernel

theorem hiRemainderEq : mul lowConf lhiNorm lhiSq - Jet.rat 1 = lhiRes := by
  apply exact_tile
  decide +kernel

theorem hiValid : allowed lowConf lhiBase lhiRoot.series lhiRes = true := by decide +kernel

theorem hiForceEq : mul lowConf lhiBase (Jet.adjusted lhiRoot.series lhiRes) = lhiForce := by
  apply exact_tile
  decide +kernel

theorem hiAttempt : Jet.attempt lowConf lhiBase lhiRoot.series = some lhiForce :=
  inverse lowConf lhiBase lhiRoot.series lhiNorm lhiSq lhiRes lhiForce
    hiNormEq hiSquareEq hiRemainderEq hiValid hiForceEq

end ThreeBody.Space.Tidal.Shooting.Reduce.Seven
