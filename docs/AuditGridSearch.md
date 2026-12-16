# How to classify 500,000 splits in at most 34 tests

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[Counting splits](GridSearch.md). Near the first transition a binary search identifies all the splits needing order 18. Lean checks the answer, the list of tested splits and the bound on the number of tests.

## Binary search with a record of the queries

* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.done`](../ThreeBody/SpatialSplitSearchScan.lean#L46)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.found`](../ThreeBody/SpatialSplitSearchScan.lean#L56)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.missed`](../ThreeBody/SpatialSplitSearchBudget.lean#L19)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.scan_ok`](../ThreeBody/SpatialSplitSearchBudget.lean#L39)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.half_bound`](../ThreeBody/SpatialSplitSearchBudget.lean#L71)

## Why each side has only one change of order

* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.pivot_range`](../ThreeBody/SpatialSplitSearchPivot.lean#L23)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.lower_grid`](../ThreeBody/SpatialSplitSearchPivot.lean#L27)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.upper_grid`](../ThreeBody/SpatialSplitSearchPivot.lean#L33)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.west`](../ThreeBody/SpatialSplitSearchPivot.lean#L45)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.east`](../ThreeBody/SpatialSplitSearchPivot.lean#L52)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.exact_query`](../ThreeBody/SpatialSplitSearchQuery.lean#L22)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.make_mass`](../ThreeBody/SpatialSplitSearchQuery.lean#L27)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.at_order`](../ThreeBody/SpatialSplitSearchQuery.lean#L42)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.profile`](../ThreeBody/SpatialSplitSearchProfile.lean#L27)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.Profile.left`](../ThreeBody/SpatialSplitSearchSides.lean#L23)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.Profile.right`](../ThreeBody/SpatialSplitSearchSides.lean#L34)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.Profile.middle`](../ThreeBody/SpatialSplitSearchSides.lean#L45)

## Joining both sides and bounding the calls

* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.runs`](../ThreeBody/SpatialSplitSearchFind.lean#L48)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.Pair.western`](../ThreeBody/SpatialSplitSearchFind.lean#L55)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.Pair.eastern`](../ThreeBody/SpatialSplitSearchFind.lean#L62)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.Pair.gap`](../ThreeBody/SpatialSplitSearchAnswer.lean#L19)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.Pair.bounds`](../ThreeBody/SpatialSplitSearchAnswer.lean#L31)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.Pair.correct`](../ThreeBody/SpatialSplitSearchAnswer.lean#L43)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.Pair.calls`](../ThreeBody/SpatialSplitSearchTrace.lean#L24)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.budget`](../ThreeBody/SpatialSplitSearchTrace.lean#L71)

## Exact physical interpretation for every permitted split

* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.scaled_order`](../ThreeBody/SpatialSplitSearchUnits.lean#L22)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.equivalent`](../ThreeBody/SpatialSplitSearchUnits.lean#L31)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.interval_card`](../ThreeBody/SpatialSplitSearchExact.lean#L22)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.physical_range`](../ThreeBody/SpatialSplitSearchExact.lean#L25)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.exact_set`](../ThreeBody/SpatialSplitSearchExact.lean#L35)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.exact_count`](../ThreeBody/SpatialSplitSearchExact.lean#L55)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.calls`](../ThreeBody/SpatialSplitSearchExact.lean#L60)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.classify`](../ThreeBody/SpatialSplitSearchClassify.lean#L22)

## Three examples and the sharper bound of 34 tests

* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.sample`](../ThreeBody/SpatialSplitSearchExamples.lean#L18)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.million_answers`](../ThreeBody/SpatialSplitSearchExamples.lean#L37)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.bits_spec`](../ThreeBody/SpatialSplitSearchLimit.lean#L21)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.short_trace`](../ThreeBody/SpatialSplitSearchLimit.lean#L27)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.trace_from_start`](../ThreeBody/SpatialSplitSearchLimit.lean#L49)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.trace_total`](../ThreeBody/SpatialSplitSearchLimit.lean#L55)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.tighter`](../ThreeBody/SpatialSplitSearchLimit.lean#L61)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.bits_bound`](../ThreeBody/SpatialSplitSearchLimit.lean#L68)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.limit_at`](../ThreeBody/SpatialSplitSearchLimit.lean#L72)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.million_limit`](../ThreeBody/SpatialSplitSearchLimit.lean#L76)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.calls_at`](../ThreeBody/SpatialSplitSearchLimit.lean#L82)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch.at_most_thirty_four`](../ThreeBody/SpatialSplitSearchLimit.lean#L85)
