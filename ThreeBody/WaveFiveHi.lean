module

public import ThreeBody.WaveFiveInput

@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace ThreeBody.Space.Tidal.Shooting.Reduce.Five

theorem hiBaseEq : Jet.rat 1 + ratio conf = lhiBase := by
  apply exact_tile
  decide +kernel

theorem hiNormEq : normSix conf lhiBase = lhiNorm := by
  apply exact_tile
  decide +kernel

theorem hiSquareEq : sqr conf (Jet.pure lhiRoot.series) = lhiSq := by
  apply exact_tile
  decide +kernel

theorem hiRemainderEq : mul conf lhiNorm lhiSq - Jet.rat 1 = lhiRes := by
  apply exact_tile
  decide +kernel

theorem hiValid : allowed conf lhiBase lhiRoot.series lhiRes = true := by decide +kernel

theorem hiForceEq : mul conf lhiBase (Jet.adjusted lhiRoot.series lhiRes) = lhiForce := by
  apply exact_tile
  decide +kernel

theorem hiAttempt : Jet.attempt conf lhiBase lhiRoot.series = some lhiForce :=
  inverse conf lhiBase lhiRoot.series lhiNorm lhiSq lhiRes lhiForce
    hiNormEq hiSquareEq hiRemainderEq hiValid hiForceEq

end ThreeBody.Space.Tidal.Shooting.Reduce.Five
