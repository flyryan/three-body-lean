module

public import ThreeBody.SpatialMassProbeCount

/-! # All half-million splits of a million light mass units -/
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

theorem marks6 : Fence (11701288/10^6) 1000000 486176 486181 := by
  refine build (by decide) (by decide) (by decide)
    (by norm_num [MassBand.cap,floorLevel]) ?_ ?_ ?_ ?_
  · convert split486175 using 1
    norm_num [Transfer.part]
  · convert split486176 using 1
    norm_num [Transfer.part]
  · convert split486181 using 1
    norm_num [Transfer.part]
  · convert split486182 using 1
    norm_num [Transfer.part]

theorem marks78 : Fence (11701300/10^6) 1000000 486140 486217 := by
  refine build (by decide) (by decide) (by decide)
    (by norm_num [MassBand.cap,floorLevel]) ?_ ?_ ?_ ?_
  · convert split486139 using 1
    norm_num [Transfer.part]
  · convert split486140 using 1
    norm_num [Transfer.part]
  · convert split486217 using 1
    norm_num [Transfer.part]
  · convert split486218 using 1
    norm_num [Transfer.part]

theorem marks214 : Fence (11701380/10^6) 1000000 486072 486285 := by
  refine build (by decide) (by decide) (by decide)
    (by norm_num [MassBand.cap,floorLevel]) ?_ ?_ ?_ ?_
  · convert split486071 using 1
    norm_num [Transfer.part]
  · convert split486072 using 1
    norm_num [Transfer.part]
  · convert split486285 using 1
    norm_num [Transfer.part]
  · convert split486286 using 1
    norm_num [Transfer.part]

/-- Counts among all splits into positive integer units. -/
theorem million (hg : 0<G) (hw : 0<w) :
    (choices G (11701288/10^6) w 1000000).card=6 ∧
    (choices G (11701300/10^6) w 1000000).card=78 ∧
    (choices G (11701380/10^6) w 1000000).card=214 := by
  rw [marks6.count hg hw (by norm_num),marks78.count hg hw (by norm_num),
    marks214.count hg hw (by norm_num)]
  decide

end MassProbe
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
