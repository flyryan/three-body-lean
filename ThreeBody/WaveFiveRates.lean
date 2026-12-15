module

public import ThreeBody.WaveFiveField

@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace ThreeBody.Space.Tidal.Shooting.Reduce.Five

def cols : Axis → Jet := columns luturn luwork luleft luright lubarLeft lubarRight lurange lupace

theorem productTurn : product conf lpoly.series rates .turn = luturn := by
  apply exact_tile
  decide +kernel

theorem productWork : product conf lpoly.series rates .work = luwork := by
  apply exact_tile
  decide +kernel

theorem productLeft : product conf lpoly.series rates .left = luleft := by
  apply exact_tile
  decide +kernel

theorem productRight : product conf lpoly.series rates .right = luright := by
  apply exact_tile
  decide +kernel

theorem productBarleft : product conf lpoly.series rates .barLeft = lubarLeft := by
  apply exact_tile
  decide +kernel

theorem productBarright : product conf lpoly.series rates .barRight = lubarRight := by
  apply exact_tile
  decide +kernel

theorem productRange : product conf lpoly.series rates .range = lurange := by
  apply exact_tile
  decide +kernel

theorem productPace : product conf lpoly.series rates .pace = lupace := by
  apply exact_tile
  decide +kernel

theorem parts : ∀ i, product conf lpoly.series rates i = cols i := by
  intro i
  cases i
  · exact productTurn
  · exact productWork
  · exact productLeft
  · exact productRight
  · exact productBarleft
  · exact productBarright
  · exact productRange
  · exact productPace

end ThreeBody.Space.Tidal.Shooting.Reduce.Five
