module

public import ThreeBody.WaveFiveInput

@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace ThreeBody.Space.Tidal.Shooting.Reduce.Five

theorem loBaseEq : Jet.rat 1 - ratio conf = lloBase := by
  apply exact_tile
  decide +kernel

theorem loNormEq : normSix conf lloBase = lloNorm := by
  apply exact_tile
  decide +kernel

theorem loSquareEq : sqr conf (Jet.pure lloRoot.series) = lloSq := by
  apply exact_tile
  decide +kernel

theorem loRemainderEq : mul conf lloNorm lloSq - Jet.rat 1 = lloRes := by
  apply exact_tile
  decide +kernel

theorem loValid : allowed conf lloBase lloRoot.series lloRes = true := by decide +kernel

theorem loForceEq : mul conf lloBase (Jet.adjusted lloRoot.series lloRes) = lloForce := by
  apply exact_tile
  decide +kernel

theorem loAttempt : Jet.attempt conf lloBase lloRoot.series = some lloForce :=
  inverse conf lloBase lloRoot.series lloNorm lloSq lloRes lloForce
    loNormEq loSquareEq loRemainderEq loValid loForceEq

end ThreeBody.Space.Tidal.Shooting.Reduce.Five
