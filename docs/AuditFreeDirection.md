# A test for infinitely many motions at order 15

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[Try both signs of one square root](FreeDirection.md). The possible sixteenth coefficients form at most one interval of positive length and finitely many isolated values.

## The finite bound when no velocity component remains free

* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.MatchAt.eight`](../ThreeBody/SpatialPrefixShared.lean#L62)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.facts`](../ThreeBody/SpatialPrefixShared.lean#L84)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.rel`](../ThreeBody/SpatialPrefixShared.lean#L113)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.Rel.free`](../ThreeBody/SpatialPrefixShared.lean#L124)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.across`](../ThreeBody/SpatialPrefixSide.lean#L50)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.zero_lateral`](../ThreeBody/SpatialPrefixSide.lean#L59)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.Rel.product`](../ThreeBody/SpatialPrefixSide.lean#L67)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.along`](../ThreeBody/SpatialPrefixSide.lean#L82)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.aligned`](../ThreeBody/SpatialPrefixSide.lean#L91)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.Aligned.fifteen`](../ThreeBody/SpatialPrefixComplete.lean#L49)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.Aligned.sixteen`](../ThreeBody/SpatialPrefixComplete.lean#L59)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.complete`](../ThreeBody/SpatialPrefixComplete.lean#L71)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.keys`](../ThreeBody/SpatialPrefixComplete.lean#L85)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.completion`](../ThreeBody/SpatialPrefixBound.lean#L51)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.explain`](../ThreeBody/SpatialPrefixBound.lean#L66)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.bounded`](../ThreeBody/SpatialPrefixBound.lean#L76)

## All possible next values and the two-sign test

* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.vary`](../ThreeBody/SpatialPrefixRange.lean#L52)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.rate_pos`](../ThreeBody/SpatialPrefixRange.lean#L68)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.quadratic`](../ThreeBody/SpatialPrefixRange.lean#L73)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.ends_free`](../ThreeBody/SpatialPrefixRange.lean#L82)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.nontrivial`](../ThreeBody/SpatialPrefixRange.lean#L86)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.contains`](../ThreeBody/SpatialPrefixRange.lean#L91)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.free_fill`](../ThreeBody/SpatialPrefixRange.lean#L102)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.fill`](../ThreeBody/SpatialPrefixRange.lean#L117)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.collect`](../ThreeBody/SpatialPrefixIntervals.lean#L53)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.base_same`](../ThreeBody/SpatialPrefixIntervals.lean#L68)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.ends_eq`](../ThreeBody/SpatialPrefixIntervals.lean#L77)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.segments`](../ThreeBody/SpatialPrefixIntervals.lean#L92)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.order_mix`](../ThreeBody/SpatialPrefixMonotone.lean#L48)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.same_strength`](../ThreeBody/SpatialPrefixMonotone.lean#L76)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.low_equal`](../ThreeBody/SpatialPrefixMonotone.lean#L84)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.high_equal`](../ThreeBody/SpatialPrefixMonotone.lean#L95)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.one_sign`](../ThreeBody/SpatialPrefixUnique.lean#L50)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.unique_key`](../ThreeBody/SpatialPrefixUnique.lean#L68)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.varying`](../ThreeBody/SpatialPrefixUnique.lean#L78)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.one_interval`](../ThreeBody/SpatialPrefixUnique.lean#L84)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.recover_mix`](../ThreeBody/SpatialPrefixTest.lean#L57)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.recover_zero`](../ThreeBody/SpatialPrefixTest.lean#L66)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.test`](../ThreeBody/SpatialPrefixTest.lean#L86)

## Physical realization and a continuum of distinct first collisions

* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.Actual.member`](../ThreeBody/SpatialPrefixPhysical.lean#L64)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.Union.starts`](../ThreeBody/SpatialPrefixPhysical.lean#L73)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.Initial.actual`](../ThreeBody/SpatialPrefixPhysical.lean#L85)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.physical`](../ThreeBody/SpatialPrefixPhysical.lean#L92)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.finite_values`](../ThreeBody/SpatialPrefixPhysical.lean#L100)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.realize`](../ThreeBody/SpatialPrefixRealize.lean#L52)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.free_realize`](../ThreeBody/SpatialPrefixRealize.lean#L70)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.many`](../ThreeBody/SpatialPrefixDichotomy.lean#L60)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.Many.unbounded`](../ThreeBody/SpatialPrefixDichotomy.lean#L78)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.dichotomy`](../ThreeBody/SpatialPrefixDichotomy.lean#L91)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.explicit`](../ThreeBody/SpatialPrefixDichotomy.lean#L102)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prefix.finite_orbits`](../ThreeBody/SpatialPrefixDichotomy.lean#L106)
