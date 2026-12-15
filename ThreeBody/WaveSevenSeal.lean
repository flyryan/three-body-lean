module

public import ThreeBody.WaveSevenBalance
public import ThreeBody.WaveSevenView0T84

@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace ThreeBody.Space.Tidal.Shooting.Reduce.Seven

def formula : Numerical.Formula := ⟨lView0T84.series,19/10^17⟩

theorem bound : Priced conf formula :=
  quoted loose_bound proofView0T84

end ThreeBody.Space.Tidal.Shooting.Reduce.Seven
