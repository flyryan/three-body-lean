module

public import ThreeBody.SpatialMassProbeSix

/-! # Four certificates for a heavy mass of 11701300 -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassProbe
open Rarity.Arc Rarity.Opt Rarity.MassBand
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}

set_option maxHeartbeats 12000000
set_option maxRecDepth 6200

theorem split486139 : Outside (11701300/10^6) (486139/10^6) := by
  have h : no (11701300/10^6) (486139/10^6)
      (915563771639577188914053998/10^30) (323038751781520734960825097480/10^30) (344882283023042604917614692078043/10^30) := by
    unfold no box exclude reject
    decide +kernel
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using no.exterior h

theorem split486140 : Inside (11701300/10^6) (486140/10^6) := by
  have h : yes (11701300/10^6) (486140/10^6)
      (915431352971374640694377650/10^30) (323039898175587329767556880388/10^30) := by
    unfold yes box includePoint allow
    decide +kernel
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using yes.interior h

theorem split486217 : Inside (11701300/10^6) (486217/10^6) := by
  have h : yes (11701300/10^6) (486217/10^6)
      (905269584181294571982550538/10^30) (323118549724067884087738713007/10^30) := by
    unfold yes box includePoint allow
    decide +kernel
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using yes.interior h

theorem split486218 : Outside (11701300/10^6) (486218/10^6) := by
  have h : no (11701300/10^6) (486218/10^6)
      (905138046497296039610309315/10^30) (323119469154192968628008834119/10^30) (345047573194886169037196139985278/10^30) := by
    unfold no box exclude reject
    decide +kernel
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using no.exterior h

end MassProbe
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
