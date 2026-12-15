module

public import ThreeBody.WaveFiveRates

@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace ThreeBody.Space.Tidal.Shooting.Reduce.Five

theorem whole : assemble ltorque lpoly.series cols = lrem := by
  apply exact_tile
  decide +kernel

theorem high : lpoly.series.above 1 = true := by decide +kernel

theorem nonnegative : 0 ≤ lrem.error := by decide +kernel

theorem annihilate : cancel lrem = true := by decide +kernel

theorem polynomial : Checked conf lpoly.series lrem.error :=
  certify dynamics parts whole ordered high nonnegative annihilate

theorem compact : Jet.pure (condense lpoly.series) = lcompress := by
  apply exact_tile
  decide +kernel

def formula : Numerical.Formula := ⟨lcompress.series,23/10^13⟩

theorem enough : tailCost conf lrem.error ≤ 23/10^13 := by decide +kernel

theorem bound : Priced conf formula :=
  priced polynomial (congrArg Jet.series compact) enough

end ThreeBody.Space.Tidal.Shooting.Reduce.Five
