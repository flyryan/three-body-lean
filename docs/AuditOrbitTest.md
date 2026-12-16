# Testing two starts and distinguishing a list with one observation

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[One reading](OrbitTest.md) can separate the different size histories in a countable list outside a countable set of times. A finite list allows a rational time and positive error margins. The executable Lean test compares rational starting data directly.

## An exact comparison of starting data allowing changes of scale

* [`Space.Tidal.LongRange.Impact.QuotientTest.input_iff`](../ThreeBody/SpatialScaleValues.lean#L43)
* [`Space.Tidal.LongRange.Impact.QuotientTest.input_scale`](../ThreeBody/SpatialScaleValues.lean#L48)
* [`Space.Tidal.LongRange.Impact.QuotientTest.of_scale`](../ThreeBody/SpatialScaleValues.lean#L54)
* [`Space.Tidal.LongRange.Impact.QuotientTest.scale_iff`](../ThreeBody/SpatialScaleEquivalence.lean#L26)
* [`Space.Tidal.LongRange.Impact.QuotientTest.reweight`](../ThreeBody/SpatialScaleEquivalence.lean#L39)
* [`Space.Tidal.LongRange.Impact.QuotientTest.name_iff`](../ThreeBody/SpatialScaleEquivalence.lean#L48)
* [`Space.Tidal.LongRange.Impact.QuotientTest.read_eq`](../ThreeBody/SpatialScaleTransport.lean#L29)
* [`Space.Tidal.LongRange.Impact.QuotientTest.read_mul`](../ThreeBody/SpatialScaleTransport.lean#L36)
* [`Space.Tidal.LongRange.Impact.QuotientTest.read_match`](../ThreeBody/SpatialScaleTransport.lean#L41)
* [`Space.Tidal.LongRange.Impact.QuotientTest.reorder_lift`](../ThreeBody/SpatialScaleTransport.lean#L55)
* [`Space.Tidal.LongRange.Impact.QuotientTest.Launch.ordinary`](../ThreeBody/SpatialScaleLaunch.lean#L51)
* [`Space.Tidal.LongRange.Impact.QuotientTest.Launch.table_eq`](../ThreeBody/SpatialScaleLaunch.lean#L57)
* [`Space.Tidal.LongRange.Impact.QuotientTest.all_names`](../ThreeBody/SpatialScaleLaunch.lean#L75)
* [`Space.Tidal.LongRange.Impact.QuotientTest.fits_iff`](../ThreeBody/SpatialScaleLaunch.lean#L80)
* [`Space.Tidal.LongRange.Impact.QuotientTest.invalid_iff`](../ThreeBody/SpatialScaleDecision.lean#L38)
* [`Space.Tidal.LongRange.Impact.QuotientTest.accepted`](../ThreeBody/SpatialScaleDecision.lean#L46)
* [`Space.Tidal.LongRange.Impact.QuotientTest.rejected`](../ThreeBody/SpatialScaleDecision.lean#L51)
* [`Space.Tidal.LongRange.Impact.QuotientTest.whole`](../ThreeBody/SpatialScaleDecision.lean#L58)
* [`Space.Tidal.LongRange.Impact.QuotientTest.sound`](../ThreeBody/SpatialScaleDecision.lean#L68)
* [`Space.Tidal.LongRange.Impact.QuotientTest.complete_on`](../ThreeBody/SpatialScaleDecision.lean#L75)
* [`Space.Tidal.LongRange.Impact.QuotientTest.recurrent`](../ThreeBody/SpatialScaleDecision.lean#L82)

## A worked comparison and the limit of the scalar inverse

* [`Space.Tidal.LongRange.Impact.QuotientTest.Example.base_ok`](../ThreeBody/SpatialScaleExamples.lean#L46)
* [`Space.Tidal.LongRange.Impact.QuotientTest.Example.moved_ok`](../ThreeBody/SpatialScaleExamples.lean#L47)
* [`Space.Tidal.LongRange.Impact.QuotientTest.Example.change_ok`](../ThreeBody/SpatialScaleExamples.lean#L48)
* [`Space.Tidal.LongRange.Impact.QuotientTest.Example.rejected_input`](../ThreeBody/SpatialScaleExamples.lean#L50)
* [`Space.Tidal.LongRange.Impact.QuotientTest.Example.equivalent`](../ThreeBody/SpatialScaleExamples.lean#L53)
* [`Space.Tidal.LongRange.Impact.QuotientTest.Example.different`](../ThreeBody/SpatialScaleExamples.lean#L56)
* [`Space.Tidal.LongRange.Impact.QuotientTest.Example.constants`](../ThreeBody/SpatialScaleExamples.lean#L60)
* [`Space.Tidal.LongRange.Impact.QuotientTest.Example.points`](../ThreeBody/SpatialScaleExamples.lean#L63)
* [`Space.Tidal.LongRange.Impact.QuotientTest.Example.speeds`](../ThreeBody/SpatialScaleExamples.lean#L66)
* [`Space.Tidal.LongRange.Impact.QuotientTest.Example.certified`](../ThreeBody/SpatialScaleExamples.lean#L69)
* [`Space.Tidal.LongRange.Impact.QuotientTest.disagreement`](../ThreeBody/SpatialScaleDisagree.lean#L31)
* [`Space.Tidal.LongRange.Impact.QuotientTest.everywhere`](../ThreeBody/SpatialScaleDisagree.lean#L48)
* [`Space.Tidal.LongRange.Impact.QuotientTest.Example.two_checks`](../ThreeBody/SpatialScaleDisagree.lean#L59)
* [`Space.Tidal.LongRange.Impact.QuotientTest.same_spread`](../ThreeBody/SpatialScaleLimits.lean#L27)
* [`Space.Tidal.LongRange.Impact.QuotientTest.history_record`](../ThreeBody/SpatialScaleLimits.lean#L33)
* [`Space.Tidal.LongRange.Impact.QuotientTest.Example.triangle_valid`](../ThreeBody/SpatialScaleLimits.lean#L50)
* [`Space.Tidal.LongRange.Impact.QuotientTest.Example.turn_valid`](../ThreeBody/SpatialScaleLimits.lean#L51)
* [`Space.Tidal.LongRange.Impact.QuotientTest.Example.turn_distinct`](../ThreeBody/SpatialScaleLimits.lean#L54)
* [`Space.Tidal.LongRange.Impact.QuotientTest.Example.turn_sides`](../ThreeBody/SpatialScaleLimits.lean#L57)
* [`Space.Tidal.LongRange.Impact.QuotientTest.Example.limitation`](../ThreeBody/SpatialScaleLimits.lean#L63)

## How often a single observation can distinguish a countable catalogue

* [`Space.Tidal.LongRange.Impact.QuotientTest.no_accumulation`](../ThreeBody/SpatialScaleCoincidences.lean#L37)
* [`Space.Tidal.LongRange.Impact.QuotientTest.finite_on`](../ThreeBody/SpatialScaleCoincidences.lean#L45)
* [`Space.Tidal.LongRange.Impact.QuotientTest.countable_coincidences`](../ThreeBody/SpatialScaleCoincidences.lean#L53)
* [`Space.Tidal.LongRange.Impact.QuotientTest.Entry.countable`](../ThreeBody/SpatialScaleCatalogue.lean#L47)
* [`Space.Tidal.LongRange.Impact.QuotientTest.Entry.finite`](../ThreeBody/SpatialScaleCatalogue.lean#L54)
* [`Space.Tidal.LongRange.Impact.QuotientTest.catalogue`](../ThreeBody/SpatialScaleCatalogue.lean#L68)
* [`Space.Tidal.LongRange.Impact.QuotientTest.pick`](../ThreeBody/SpatialScaleReading.lean#L35)
* [`Space.Tidal.LongRange.Impact.QuotientTest.agree_with`](../ThreeBody/SpatialScaleReading.lean#L45)
* [`Space.Tidal.LongRange.Impact.QuotientTest.simultaneous`](../ThreeBody/SpatialScaleReading.lean#L54)

## Rational observation times and tolerances for finite catalogues

* [`Space.Tidal.LongRange.Impact.QuotientTest.Entry.continuous`](../ThreeBody/SpatialScaleMargin.lean#L31)
* [`Space.Tidal.LongRange.Impact.QuotientTest.room`](../ThreeBody/SpatialScaleMargin.lean#L35)
* [`Space.Tidal.LongRange.Impact.QuotientTest.margin`](../ThreeBody/SpatialScaleMargin.lean#L59)
* [`Space.Tidal.LongRange.Impact.QuotientTest.finite_errors`](../ThreeBody/SpatialScaleReliable.lean#L30)
* [`Space.Tidal.LongRange.Impact.QuotientTest.reliable_reading`](../ThreeBody/SpatialScaleReliable.lean#L39)
* [`Space.Tidal.LongRange.Impact.QuotientTest.shared_interval`](../ThreeBody/SpatialScaleObservation.lean#L28)
* [`Space.Tidal.LongRange.Impact.QuotientTest.early`](../ThreeBody/SpatialScaleObservation.lean#L43)
