# Which rounded readings identify the required order?

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[Rounding the heavy mass](Rounding.md). Every denominator bound gives a first and a second successful precision. After the second, all finer ones work. A formula in the two closest opposing ratios gives both the sharp relative tolerance and the largest delay over changes of unit.

## What two successful precisions imply for every scalar measurement

* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.line`](../ThreeBody/SpatialRoundingBoundary.lean#L14)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.split_at`](../ThreeBody/SpatialRoundingBoundary.lean#L23)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.odd_refinement`](../ThreeBody/SpatialRoundingBoundary.lean#L37)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.twice`](../ThreeBody/SpatialRoundingSeparate.lean#L16)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.later`](../ThreeBody/SpatialRoundingSeparate.lean#L40)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.constant`](../ThreeBody/SpatialRoundingRepair.lean#L27)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.recovered`](../ThreeBody/SpatialRoundingRepair.lean#L31)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.noisy`](../ThreeBody/SpatialRoundingRepair.lean#L47)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.error`](../ThreeBody/SpatialRoundingResolution.lean#L16)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.finer`](../ThreeBody/SpatialRoundingResolution.lean#L25)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.refine_scale`](../ThreeBody/SpatialRoundingResolution.lean#L34)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.persistent`](../ThreeBody/SpatialRoundingResolution.lean#L42)

## All working binary places and a family with six consecutive failures

* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.decoded`](../ThreeBody/SpatialRoundingImpact.lean#L25)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.test_grid`](../ThreeBody/SpatialRoundingImpact.lean#L36)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.coarse`](../ThreeBody/SpatialRoundingBrackets.lean#L15)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.tail`](../ThreeBody/SpatialRoundingBrackets.lean#L27)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.passes_iff`](../ThreeBody/SpatialRoundingBrackets.lean#L40)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.range`](../ThreeBody/SpatialRoundingSeek.lean#L18)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.succeeds`](../ThreeBody/SpatialRoundingSeek.lean#L26)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.least`](../ThreeBody/SpatialRoundingSeek.lean#L37)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.limits`](../ThreeBody/SpatialRoundingProfile.lean#L21)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.both`](../ThreeBody/SpatialRoundingProfile.lean#L30)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.profile_spec`](../ThreeBody/SpatialRoundingProfile.lean#L36)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.exact_set`](../ThreeBody/SpatialRoundingProfile.lean#L49)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.valid`](../ThreeBody/SpatialRoundingProfile.lean#L55)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.use_grid`](../ThreeBody/SpatialRoundingProfile.lean#L60)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.restrict`](../ThreeBody/SpatialRoundingExample.lean#L16)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.lower_check`](../ThreeBody/SpatialRoundingExample.lean#L23)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.upper_check`](../ThreeBody/SpatialRoundingExample.lean#L26)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.six`](../ThreeBody/SpatialRoundingExample.lean#L29)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.sample_check`](../ThreeBody/SpatialRoundingExample.lean#L38)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.at_million`](../ThreeBody/SpatialRoundingExample.lean#L41)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.at_hundred`](../ThreeBody/SpatialRoundingExample.lean#L48)

## The relation to a worst-case error bar

* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.contained`](../ThreeBody/SpatialRoundingCell.lean#L15)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.within`](../ThreeBody/SpatialRoundingCell.lean#L34)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.first_limit`](../ThreeBody/SpatialRoundingCell.lean#L44)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.first_low`](../ThreeBody/SpatialRoundingBudget.lean#L15)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.second_low`](../ThreeBody/SpatialRoundingBudget.lean#L22)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.second_high`](../ThreeBody/SpatialRoundingBudget.lean#L28)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.bridge`](../ThreeBody/SpatialRoundingBudget.lean#L45)

## A sharp bound across reporting units and arbitrarily long gaps

* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.center`](../ThreeBody/SpatialRoundingLimits.lean#L15)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.lost`](../ThreeBody/SpatialRoundingLimits.lean#L35)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.far`](../ThreeBody/SpatialRoundingLimits.lean#L46)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.first`](../ThreeBody/SpatialRoundingWorst.lean#L13)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.together`](../ThreeBody/SpatialRoundingWorst.lean#L16)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.extreme`](../ThreeBody/SpatialRoundingWorst.lean#L30)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.unit_choice`](../ThreeBody/SpatialRoundingWorst.lean#L45)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.ordinary`](../ThreeBody/SpatialRoundingUnits.lean#L19)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.codes`](../ThreeBody/SpatialRoundingUnits.lean#L22)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.factor_eq`](../ThreeBody/SpatialRoundingUnits.lean#L53)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.scale_test`](../ThreeBody/SpatialRoundingUnits.lean#L66)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.pos`](../ThreeBody/SpatialRoundingScale.lean#L15)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.sum_pos`](../ThreeBody/SpatialRoundingScale.lean#L16)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.upper`](../ThreeBody/SpatialRoundingScale.lean#L19)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.centered`](../ThreeBody/SpatialRoundingScale.lean#L27)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.worst`](../ThreeBody/SpatialRoundingScale.lean#L34)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.scale_size`](../ThreeBody/SpatialRoundingLong.lean#L15)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.blocks`](../ThreeBody/SpatialRoundingLong.lean#L40)

## Relative error and the effect of keeping earlier readings

* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.interior`](../ThreeBody/SpatialRoundingRelative.lean#L24)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.from_right`](../ThreeBody/SpatialRoundingRelative.lean#L31)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.conflict`](../ThreeBody/SpatialRoundingRelative.lean#L41)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.safe`](../ThreeBody/SpatialRoundingGuarantee.lean#L16)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.relative`](../ThreeBody/SpatialRoundingGuarantee.lean#L39)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.odd`](../ThreeBody/SpatialRoundingGuarantee.lean#L45)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.same_limit`](../ThreeBody/SpatialRoundingGuarantee.lean#L50)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid.history`](../ThreeBody/SpatialRoundingHistory.lean#L19)
