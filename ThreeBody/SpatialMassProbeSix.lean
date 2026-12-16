module

public import ThreeBody.SpatialMassProbeCompare

/-! # Four certificates for a heavy mass of 11701288 -/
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

theorem split486175 : Outside (11701288/10^6) (486175/10^6) := by
  have h : no (11701288/10^6) (486175/10^6)
      (910805369799863292559978990/10^30) (323075565496863941306873326794/10^30) (344958325204616706934044569223286/10^30) := by
    unfold no box exclude reject
    decide +kernel
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using no.exterior h

theorem split486176 : Inside (11701288/10^6) (486176/10^6) := by
  have h : yes (11701288/10^6) (486176/10^6)
      (910673363910666499856822890/10^30) (323076597325937137849316833508/10^30) := by
    unfold yes box includePoint allow
    decide +kernel
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using yes.interior h

theorem split486181 : Inside (11701288/10^6) (486181/10^6) := by
  have h : yes (11701288/10^6) (486181/10^6)
      (910013508503322082048591471/10^30) (323081705013745513618430324973/10^30) := by
    unfold yes box includePoint allow
    decide +kernel
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using yes.interior h

theorem split486182 : Outside (11701288/10^6) (486182/10^6) := by
  have h : no (11701288/10^6) (486182/10^6)
      (909881570696214113553841132/10^30) (323082718844262447667013062141/10^30) (344972974551207050432214402327847/10^30) := by
    unfold no box exclude reject
    decide +kernel
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using no.exterior h

end MassProbe
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
