# Exact counts for all 500,000 splits of one million mass units

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[A million units](MillionSplits.md). At three nearby heavy masses exactly 6, 78 and 214 of the 500,000 lighter splits require order 18. Lean checks the twelve boundary points and the counts at any mass scale and positive gravity.

## A supporting quadratic excludes a whole ray

* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.cap_line`](../ThreeBody/SpatialMassProbeSupport.lean#L23)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.impossible`](../ThreeBody/SpatialMassProbeSupport.lean#L31)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.outside`](../ThreeBody/SpatialMassProbeSupport.lean#L41)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.reject_real`](../ThreeBody/SpatialMassProbeTest.lean#L30)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.allow_real`](../ThreeBody/SpatialMassProbeTest.lean#L38)

## Rational sign tests with physical conclusions

* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.cast_reject`](../ThreeBody/SpatialMassProbeCast.lean#L25)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.cast_allow`](../ThreeBody/SpatialMassProbeCast.lean#L33)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.curve_cast`](../ThreeBody/SpatialMassProbeRational.lean#L37)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.box.input`](../ThreeBody/SpatialMassProbeRational.lean#L42)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.Input.curve`](../ThreeBody/SpatialMassProbeCompare.lean#L23)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.yes.interior`](../ThreeBody/SpatialMassProbeCompare.lean#L27)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.no.exterior`](../ThreeBody/SpatialMassProbeCompare.lean#L34)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.bracket`](../ThreeBody/SpatialMassProbeCompare.lean#L42)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.Inside.locate`](../ThreeBody/SpatialMassProbeCompare.lean#L49)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.Outside.locate`](../ThreeBody/SpatialMassProbeCompare.lean#L52)

## Twelve exact boundary certificates

* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.split486175`](../ThreeBody/SpatialMassProbeSix.lean#L20)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.split486176`](../ThreeBody/SpatialMassProbeSix.lean#L27)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.split486181`](../ThreeBody/SpatialMassProbeSix.lean#L34)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.split486182`](../ThreeBody/SpatialMassProbeSix.lean#L41)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.split486139`](../ThreeBody/SpatialMassProbeSecond.lean#L20)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.split486140`](../ThreeBody/SpatialMassProbeSecond.lean#L27)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.split486217`](../ThreeBody/SpatialMassProbeSecond.lean#L34)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.split486218`](../ThreeBody/SpatialMassProbeSecond.lean#L41)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.split486071`](../ThreeBody/SpatialMassProbeThird.lean#L20)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.split486072`](../ThreeBody/SpatialMassProbeThird.lean#L27)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.split486285`](../ThreeBody/SpatialMassProbeThird.lean#L34)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.split486286`](../ThreeBody/SpatialMassProbeThird.lean#L41)

## All integer splits, every mass unit and every positive gravity

* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.Inside.opens`](../ThreeBody/SpatialMassProbeFence.lean#L28)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.build`](../ThreeBody/SpatialMassProbeFence.lean#L35)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.Fence.indices`](../ThreeBody/SpatialMassProbeFence.lean#L51)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.Fence.both`](../ThreeBody/SpatialMassProbePhysical.lean#L20)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.read_masses`](../ThreeBody/SpatialMassProbePhysical.lean#L28)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.Fence.all_masses`](../ThreeBody/SpatialMassProbePhysical.lean#L49)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.Fence.splits`](../ThreeBody/SpatialMassProbeCount.lean#L28)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.Fence.count`](../ThreeBody/SpatialMassProbeCount.lean#L49)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.marks6`](../ThreeBody/SpatialMassProbeMillion.lean#L17)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.marks78`](../ThreeBody/SpatialMassProbeMillion.lean#L29)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.marks214`](../ThreeBody/SpatialMassProbeMillion.lean#L41)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe.million`](../ThreeBody/SpatialMassProbeMillion.lean#L54)
