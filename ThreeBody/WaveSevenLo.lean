module

public import ThreeBody.WaveSevenInput

@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace ThreeBody.Space.Tidal.Shooting.Reduce.Seven

theorem loBaseEq : Jet.rat 1 - ratio lowConf = lloBase := by
  apply exact_tile
  decide +kernel

theorem loNormEq : normSix lowConf lloBase = lloNorm := by
  apply exact_tile
  decide +kernel

theorem loSquareEq : sqr lowConf (Jet.pure lloRoot.series) = lloSq := by
  apply exact_tile
  decide +kernel

theorem loRemainderEq : mul lowConf lloNorm lloSq - Jet.rat 1 = lloRes := by
  apply exact_tile
  decide +kernel

theorem loValid : allowed lowConf lloBase lloRoot.series lloRes = true := by decide +kernel

theorem loForceEq : mul lowConf lloBase (Jet.adjusted lloRoot.series lloRes) = lloForce := by
  apply exact_tile
  decide +kernel

theorem loAttempt : Jet.attempt lowConf lloBase lloRoot.series = some lloForce :=
  inverse lowConf lloBase lloRoot.series lloNorm lloSq lloRes lloForce
    loNormEq loSquareEq loRemainderEq loValid loForceEq

end ThreeBody.Space.Tidal.Shooting.Reduce.Seven
