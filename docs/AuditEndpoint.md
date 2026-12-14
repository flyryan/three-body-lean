# Position forecasts at the earliest possible triple collision

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[The endpoint test](Endpoint.md) · [Examples](../checks/README.md#testing-the-earliest-date) · [Positive energy](PositiveTime.md) · [Negative energy](RadialTime.md)

## The force and velocity tests are necessary at equality

* [`Space.Horizon.PositiveTime.forced_excess`](../ThreeBody/SpatialPositiveExcess.lean#L30)
* [`Space.Horizon.PositiveTime.first_pos`](../ThreeBody/SpatialPositiveForced.lean#L29)
* [`Space.Horizon.PositiveTime.forced_accel`](../ThreeBody/SpatialPositiveForced.lean#L38)
* [`Space.Horizon.PositiveTime.forced`](../ThreeBody/SpatialPositiveForced.lean#L50)
* [`Space.Horizon.PositiveTime.strictly_past`](../ThreeBody/SpatialPositiveForced.lean#L64)

## The radial series and the physical time integral

* [`Sundman.RadialSeries.element_cont`](../ThreeBody/RadialSeriesIntegral.lean#L22)
* [`Sundman.RadialSeries.flight_rate`](../ThreeBody/RadialSeriesIntegral.lean#L30)
* [`Sundman.RadialSeries.element_at`](../ThreeBody/RadialSeriesIntegral.lean#L36)
* [`Sundman.RadialSeries.element_pos`](../ThreeBody/RadialSeriesIntegral.lean#L39)
* [`Sundman.RadialSeries.flight_cont`](../ThreeBody/RadialSeriesIntegral.lean#L43)
* [`Sundman.RadialSeries.flight_zero`](../ThreeBody/RadialSeriesIntegral.lean#L46)
* [`Sundman.RadialSeries.flight_strict`](../ThreeBody/RadialSeriesIntegral.lean#L48)
* [`Sundman.RadialSeries.flight_pos`](../ThreeBody/RadialSeriesIntegral.lean#L56)
* [`Sundman.RadialSeries.compare_from_zero`](../ThreeBody/RadialSeriesIntegral.lean#L59)
* [`Sundman.RadialSeries.radial_rates`](../ThreeBody/RadialSeriesPrimitive.lean#L14)
* [`Sundman.RadialSeries.lower_flight`](../ThreeBody/RadialSeriesPrimitive.lean#L27)
* [`Sundman.RadialSeries.flight_upper`](../ThreeBody/RadialSeriesPrimitive.lean#L36)
* [`Sundman.RadialSeries.flight_series`](../ThreeBody/RadialSeriesPrimitive.lean#L47)
* [`Sundman.RadialSeries.element_mono`](../ThreeBody/RadialSeriesRadius.lean#L14)
* [`Sundman.RadialSeries.time_lower`](../ThreeBody/RadialSeriesRadius.lean#L26)
* [`Sundman.RadialSeries.time_onto`](../ThreeBody/RadialSeriesRadius.lean#L33)
* [`Sundman.RadialSeries.distance_eq`](../ThreeBody/RadialSeriesRadius.lean#L52)
* [`Sundman.RadialSeries.distance_spec`](../ThreeBody/RadialSeriesRadius.lean#L56)
* [`Sundman.RadialSeries.distance_cont`](../ThreeBody/RadialSeriesInverse.lean#L14)
* [`Sundman.RadialSeries.distance_end`](../ThreeBody/RadialSeriesInverse.lean#L36)
* [`Sundman.RadialSeries.escape_pos`](../ThreeBody/RadialSeriesInverse.lean#L51)
* [`Sundman.RadialSeries.element_inv`](../ThreeBody/RadialSeriesInverse.lean#L54)
* [`Sundman.RadialSeries.distance_rate`](../ThreeBody/RadialSeriesInverse.lean#L59)
* [`Sundman.RadialSeries.radiusIn_pos`](../ThreeBody/RadialSeriesIncoming.lean#L17)
* [`Sundman.RadialSeries.radiusIn_deriv`](../ThreeBody/RadialSeriesIncoming.lean#L21)
* [`Sundman.RadialSeries.speedIn_deriv`](../ThreeBody/RadialSeriesIncoming.lean#L27)
* [`Sundman.RadialSeries.speedIn_energy`](../ThreeBody/RadialSeriesIncoming.lean#L39)
* [`Sundman.RadialSeries.radiusIn_end`](../ThreeBody/RadialSeriesIncoming.lean#L45)

## Building the whole incoming solution and checking the endpoint

* [`Space.Horizon.PositiveTime.strength_pos`](../ThreeBody/SpatialPositiveFit.lean#L27)
* [`Space.Horizon.PositiveTime.kinetic_eq`](../ThreeBody/SpatialPositiveFit.lean#L30)
* [`Space.Horizon.PositiveTime.strength_eq`](../ThreeBody/SpatialPositiveFit.lean#L37)
* [`Space.Horizon.PositiveTime.inwards`](../ThreeBody/SpatialPositiveFit.lean#L45)
* [`Space.Horizon.PositiveTime.first_integral`](../ThreeBody/SpatialPositiveFit.lean#L52)
* [`Space.Horizon.PositiveTime.relative_speed`](../ThreeBody/SpatialPositiveFit.lean#L61)
* [`Space.Horizon.PositiveTime.position_rate`](../ThreeBody/SpatialPositivePath.lean#L37)
* [`Space.Horizon.PositiveTime.position_ordinary`](../ThreeBody/SpatialPositivePath.lean#L41)
* [`Space.Horizon.PositiveTime.energy_eq`](../ThreeBody/SpatialPositivePath.lean#L51)
* [`Space.Horizon.PositiveTime.velocity_rate`](../ThreeBody/SpatialPositivePath.lean#L65)
* [`Space.Horizon.PositiveTime.laws`](../ThreeBody/SpatialPositiveLaws.lean#L29)
* [`Space.Horizon.PositiveTime.flight`](../ThreeBody/SpatialPositiveLaws.lean#L48)
* [`Space.Horizon.PositiveTime.initial`](../ThreeBody/SpatialPositiveLaws.lean#L52)
* [`Space.Horizon.PositiveTime.whole`](../ThreeBody/SpatialPositiveLaws.lean#L66)
* [`Space.Horizon.PositiveTime.position_end`](../ThreeBody/SpatialPositiveEnd.lean#L24)
* [`Space.Horizon.PositiveTime.aligned_end`](../ThreeBody/SpatialPositiveEnd.lean#L35)
* [`Space.Horizon.PositiveTime.interval`](../ThreeBody/SpatialPositiveEnd.lean#L44)
* [`Space.Horizon.PositiveTime.attained_iff`](../ThreeBody/SpatialPositiveEnd.lean#L56)
* [`Space.Horizon.PositiveTime.survives_iff`](../ThreeBody/SpatialPositiveEnd.lean#L71)

## An exact decision at the critical inward speed

* [`Space.Horizon.PositiveTime.clocks_meet`](../ThreeBody/SpatialPositiveThreshold.lean#L26)
* [`Space.Horizon.PositiveTime.threshold`](../ThreeBody/SpatialPositiveThreshold.lean#L39)
* [`Space.Horizon.PositiveTime.weak_deficit`](../ThreeBody/SpatialPositiveThreshold.lean#L53)
* [`Exact.Parameters.marginal_iff`](../ThreeBody/SpatialPositiveMarginal.lean#L22)
* [`Exact.Parameters.marginal_all`](../ThreeBody/SpatialPositiveMarginal.lean#L33)
* [`Exact.Parameters.speed_remaining`](../ThreeBody/SpatialPositiveMarginal.lean#L39)

## Three possible answers before constructing any trajectory

* [`Space.Enclosures.Problem.staticFuture_ok`](../ThreeBody/SpatialEndpointTime.lean#L22)
* [`Space.Enclosures.Problem.remaining`](../ThreeBody/SpatialEndpointTime.lean#L35)
* [`Space.Enclosures.Problem.firstDate_pos`](../ThreeBody/SpatialEndpointTime.lean#L51)
* [`Space.Enclosures.Problem.firstDate_iff`](../ThreeBody/SpatialEndpointTime.lean#L60)
* [`Space.Enclosures.Problem.complete_ok`](../ThreeBody/SpatialEndpointDecision.lean#L29)
* [`Space.Enclosures.Problem.impact_iff`](../ThreeBody/SpatialEndpointDecision.lean#L37)
* [`Space.Enclosures.Problem.beyond_iff`](../ThreeBody/SpatialEndpointDecision.lean#L44)
* [`Space.Enclosures.Problem.beyond_ok`](../ThreeBody/SpatialEndpointDecision.lean#L52)
* [`Space.Enclosures.Problem.impact_domain`](../ThreeBody/SpatialEndpointDecision.lean#L60)
* [`Space.Enclosures.Problem.zero_energy`](../ThreeBody/SpatialEndpointRational.lean#L21)
* [`Space.Enclosures.Problem.rational_date`](../ThreeBody/SpatialEndpointRational.lean#L26)
* [`Space.Enclosures.Problem.impact_zero`](../ThreeBody/SpatialEndpointRational.lean#L38)
* [`Space.Enclosures.Problem.zero_cut`](../ThreeBody/SpatialEndpointRational.lean#L46)

## Extending the search and answering more position requests

* [`Space.Enclosures.Problem.dateSafe_ok`](../ThreeBody/SpatialEndpointQuery.lean#L25)
* [`Space.Enclosures.Problem.supported_ok`](../ThreeBody/SpatialEndpointQuery.lean#L48)
* [`Space.Enclosures.Problem.assess_complete`](../ThreeBody/SpatialEndpointSearch.lean#L24)
* [`Space.Enclosures.Problem.assess_impact`](../ThreeBody/SpatialEndpointSearch.lean#L31)
* [`Space.Enclosures.Problem.assess_beyond`](../ThreeBody/SpatialEndpointSearch.lean#L40)
* [`Space.Enclosures.Problem.identifies_complete`](../ThreeBody/SpatialEndpointSearch.lean#L48)
* [`Space.Enclosures.Problem.date_answerable`](../ThreeBody/SpatialEndpointAnswer.lean#L19)
* [`Space.Enclosures.Problem.forecast_iff`](../ThreeBody/SpatialEndpointAnswer.lean#L35)
* [`Space.Enclosures.Problem.forecast_ok`](../ThreeBody/SpatialEndpointAnswer.lean#L40)
* [`Space.Enclosures.Problem.forecast_extends`](../ThreeBody/SpatialEndpointAnswer.lean#L53)
* [`Space.Enclosures.Problem.forecast_complete`](../ThreeBody/SpatialEndpointAnswer.lean#L61)

## Two scalene triangles at the speed and time boundaries

* [`Space.Enclosures.TimeExamples.edge_valid`](../ThreeBody/SpatialEndpointScalene.lean#L25)
* [`Space.Enclosures.TimeExamples.date_valid`](../ThreeBody/SpatialEndpointScalene.lean#L26)
* [`Space.Enclosures.TimeExamples.scalene_spin`](../ThreeBody/SpatialEndpointScalene.lean#L28)
* [`Space.Enclosures.TimeExamples.boundary_level`](../ThreeBody/SpatialEndpointScalene.lean#L37)
* [`Space.Enclosures.TimeExamples.boundary`](../ThreeBody/SpatialEndpointScalene.lean#L45)
* [`Space.Enclosures.TimeExamples.edge_complete`](../ThreeBody/SpatialEndpointScalene.lean#L51)
* [`Space.Enclosures.TimeExamples.free_data`](../ThreeBody/SpatialEndpointScalene.lean#L57)
* [`Space.Enclosures.TimeExamples.same_instant`](../ThreeBody/SpatialEndpointExamples.lean#L15)
* [`Space.Enclosures.TimeExamples.through_date`](../ThreeBody/SpatialEndpointExamples.lean#L25)
* [`Space.Enclosures.TimeExamples.ends_at_date`](../ThreeBody/SpatialEndpointExamples.lean#L34)
* [`Space.Enclosures.TimeExamples.incoming_verdict`](../ThreeBody/SpatialEndpointExamples.lean#L40)
* [`Space.Enclosures.TimeExamples.incoming_domain`](../ThreeBody/SpatialEndpointExamples.lean#L45)
* [`Space.Enclosures.TimeExamples.date_improves`](../ThreeBody/SpatialEndpointTests.lean#L18)
* [`Space.Enclosures.TimeExamples.missed_date`](../ThreeBody/SpatialEndpointTests.lean#L28)
* [`Space.Enclosures.TimeExamples.spinless_gain`](../ThreeBody/SpatialEndpointTests.lean#L35)
* [`Space.Enclosures.TimeExamples.every_tolerance`](../ThreeBody/SpatialEndpointTests.lean#L42)
