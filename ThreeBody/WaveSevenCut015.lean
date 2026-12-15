module

public import ThreeBody.WaveSevenStack

@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace ThreeBody.Space.Tidal.Shooting.Reduce.Seven

theorem check15 : erased entries 15 = true := by decide +kernel

end ThreeBody.Space.Tidal.Shooting.Reduce.Seven
