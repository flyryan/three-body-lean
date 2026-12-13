# One series table on both sides of a collision

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[How the crossing works](Crossing.md) · [Run it](../checks/README.md#crossing-a-collision)

## A continuous trip with a shifted clock

* [`Space.Horizon.Shared.Accurate.shift_center`](../ThreeBody/SpaceSharedShift.lean#L24)
* [`Space.Horizon.Shared.Accurate.shift_probe`](../ThreeBody/SpaceSharedShift.lean#L41)
* [`Space.Horizon.Shared.Accurate.shift_sound`](../ThreeBody/SpaceSharedShift.lean#L55)
* [`Space.Horizon.Shared.travel_count`](../ThreeBody/SpaceSharedTravel.lean#L34)
* [`Space.Horizon.Shared.travel_end`](../ThreeBody/SpaceSharedTravel.lean#L44)
* [`Space.Horizon.Shared.travel_ok`](../ThreeBody/SpaceSharedTravel.lean#L55)
* [`Space.Horizon.Shared.travel_from_zero`](../ThreeBody/SpaceSharedTravel.lean#L70)
* [`Space.Horizon.Shared.along_cache`](../ThreeBody/SpaceSharedAlong.lean#L33)
* [`Space.Horizon.Shared.along_count`](../ThreeBody/SpaceSharedAlong.lean#L39)
* [`Space.Horizon.Shared.findAlong_only`](../ThreeBody/SpaceSharedAlong.lean#L50)
* [`Space.Horizon.Shared.findAlong_pass`](../ThreeBody/SpaceSharedAlong.lean#L56)
* [`Space.Horizon.Shared.along_ok`](../ThreeBody/SpaceSharedAlong.lean#L65)

## Restarting before and after contact

* [`Space.Reading.Genuine.pages`](../ThreeBody/SpaceReadTravel.lean#L23)
* [`Space.Reading.Model.tables_ok`](../ThreeBody/SpaceReadTravel.lean#L30)
* [`Space.Reading.Model.retreat_ok`](../ThreeBody/SpaceReadTravel.lean#L40)
* [`Space.Reading.Model.retreat_count`](../ThreeBody/SpaceReadTravel.lean#L46)
* [`Space.Reading.center_bound`](../ThreeBody/SpaceReadTravel.lean#L54)
* [`Space.Reading.Model.center_ordinary`](../ThreeBody/SpaceReadTravel.lean#L64)
* [`Space.Reading.Seed.result_ok`](../ThreeBody/SpaceReadCross.lean#L43)
* [`Space.Reading.Model.crossing_count`](../ThreeBody/SpaceReadCross.lean#L51)
* [`Space.Reading.Model.crossing_ok`](../ThreeBody/SpaceReadCross.lean#L62)
* [`Space.Reading.Model.impact_ok`](../ThreeBody/SpaceReadCross.lean#L70)
* [`Space.Reading.rounded`](../ThreeBody/SpaceReadShort.lean#L26)
* [`Space.Reading.Model.short_cross`](../ThreeBody/SpaceReadShort.lean#L36)
* [`Space.Reading.Model.short_impact`](../ThreeBody/SpaceReadShort.lean#L44)
* [`Space.Reading.Model.short_direct`](../ThreeBody/SpaceReadShort.lean#L51)
