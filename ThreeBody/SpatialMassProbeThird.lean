module

public import ThreeBody.SpatialMassProbeSecond

/-! # Four certificates for a heavy mass of 11701380 -/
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

theorem split486071 : Outside (11701380/10^6) (486071/10^6) := by
  have h : no (11701380/10^6) (486071/10^6)
      (924585450368454692125033440/10^30) (322969739567851561659512808996/10^30) (344737078296205299137777014086989/10^30) := by
    unfold no box exclude reject
    decide +kernel
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using no.exterior h

theorem split486072 : Inside (11701380/10^6) (486072/10^6) := by
  have h : yes (11701380/10^6) (486072/10^6)
      (924452329132582975858751315/10^30) (322970970790900726105174287255/10^30) := by
    unfold yes box includePoint allow
    decide +kernel
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using yes.interior h

theorem split486285 : Inside (11701380/10^6) (486285/10^6) := by
  have h : yes (11701380/10^6) (486285/10^6)
      (896342583386168450613945688/10^30) (323188413438892393127487367522/10^30) := by
    unfold yes box includePoint allow
    decide +kernel
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using yes.interior h

theorem split486286 : Outside (11701380/10^6) (486286/10^6) := by
  have h : no (11701380/10^6) (486286/10^6)
      (896211794827075336026527650/10^30) (323189163387145329496376237035/10^30) (345186202846549104152774570005675/10^30) := by
    unfold no box exclude reject
    decide +kernel
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using no.exterior h

end MassProbe
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
