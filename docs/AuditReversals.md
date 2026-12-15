# When a distance decreases during permanent escape

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[Changes in distance](Reversals.md) · [Relative speeds](Speeds.md) · [Both right triangles](../Orbits.lean#L66)

## The width of the projected velocity range

* [`Space.Tidal.Sight.normal_first`](../ThreeBody/SpatialSightProjection.lean#L31)
* [`Space.Tidal.Sight.normal_second`](../ThreeBody/SpatialSightProjection.lean#L35)
* [`Space.Tidal.Sight.cross_dot`](../ThreeBody/SpatialSightProjection.lean#L39)
* [`Space.Tidal.Sight.hodograph`](../ThreeBody/SpatialSightProjection.lean#L44)
* [`Space.Tidal.Sight.velocity`](../ThreeBody/SpatialSightProjection.lean#L55)
* [`Space.Tidal.Sight.extreme`](../ThreeBody/SpatialSightProjection.lean#L64)
* [`Space.Tidal.Sight.along`](../ThreeBody/SpatialSightExtrema.lean#L34)
* [`Space.Tidal.Sight.curvature`](../ThreeBody/SpatialSightExtrema.lean#L39)
* [`Space.Tidal.Sight.stationary`](../ThreeBody/SpatialSightExtrema.lean#L44)
* [`Space.Tidal.Sight.constant_projection`](../ThreeBody/SpatialSightExtrema.lean#L51)
* [`Space.Tidal.Sight.crosses_zero`](../ThreeBody/SpatialSightExtrema.lean#L63)
* [`Space.Tidal.Sight.signs`](../ThreeBody/SpatialSightWidth.lean#L34)
* [`Space.Tidal.Sight.endpoint`](../ThreeBody/SpatialSightWidth.lean#L42)
* [`Space.Tidal.Sight.width`](../ThreeBody/SpatialSightWidth.lean#L51)

## The derivative of each long distance

* [`Space.Tidal.Sight.normal`](../ThreeBody/SpatialSightDirections.lean#L31)
* [`Space.Tidal.Sight.forward`](../ThreeBody/SpatialSightDirections.lean#L34)
* [`Space.Tidal.Sight.directions`](../ThreeBody/SpatialSightDirections.lean#L38)
* [`Space.Tidal.Sight.points`](../ThreeBody/SpatialSightDirections.lean#L56)
* [`Space.Tidal.Sight.velocities`](../ThreeBody/SpatialSightDirections.lean#L70)
* [`Space.Tidal.Sight.formula`](../ThreeBody/SpatialSightRates.lean#L36)
* [`Space.Tidal.Sight.direction_error`](../ThreeBody/SpatialSightRates.lean#L47)
* [`Space.Tidal.Sight.approximation`](../ThreeBody/SpatialSightRates.lean#L59)
* [`Space.Tidal.Sight.orthogonal`](../ThreeBody/SpatialSightConstant.lean#L31)
* [`Space.Tidal.Sight.area_pos`](../ThreeBody/SpatialSightConstant.lean#L40)
* [`Space.Tidal.Sight.periodic`](../ThreeBody/SpatialSightConstant.lean#L48)
* [`Space.Tidal.Sight.phase_rate`](../ThreeBody/SpatialSightConstant.lean#L53)
* [`Space.Tidal.Sight.constant_absolute`](../ThreeBody/SpatialSightConstant.lean#L57)
* [`Space.Tidal.Sight.absolute_limit`](../ThreeBody/SpatialSightCriterion.lean#L36)
* [`Space.Tidal.Sight.signed_limit`](../ThreeBody/SpatialSightCriterion.lean#L44)
* [`Space.Tidal.Sight.criterion`](../ThreeBody/SpatialSightCriterion.lean#L55)

## Bounding the angle from the launch

* [`Space.Tidal.Sight.projected`](../ThreeBody/SpatialSightInclination.lean#L34)
* [`Space.Tidal.Sight.momentum_floor`](../ThreeBody/SpatialSightInclination.lean#L52)
* [`Space.Tidal.Sight.inclination`](../ThreeBody/SpatialSightInclination.lean#L59)
* [`Space.Tidal.Sight.oblique`](../ThreeBody/SpatialSightExcursion.lean#L37)
* [`Space.Tidal.Sight.excursion`](../ThreeBody/SpatialSightExcursion.lean#L40)
* [`Space.Tidal.Sight.large_projection`](../ThreeBody/SpatialSightExcursion.lean#L54)
* [`Space.Tidal.Sight.moving`](../ThreeBody/SpatialSightExcursion.lean#L63)

## When escape includes repeated approach

* [`Space.Tidal.Sight.above`](../ThreeBody/SpatialSightWindow.lean#L41)
* [`Space.Tidal.Sight.below`](../ThreeBody/SpatialSightWindow.lean#L51)
* [`Space.Tidal.Sight.window`](../ThreeBody/SpatialSightWindow.lean#L61)
* [`Space.Tidal.Sight.outward`](../ThreeBody/SpatialSightWindow.lean#L69)
* [`Space.Tidal.Sight.approach`](../ThreeBody/SpatialSightWindow.lean#L79)
* [`Space.Tidal.Sight.reversal`](../ThreeBody/SpatialSightReversal.lean#L37)
* [`Space.Tidal.Sight.observe`](../ThreeBody/SpatialSightObserve.lean#L47)

## The two spatial boxes

* [`Space.Tidal.Sight.first_margin`](../ThreeBody/SpatialSightFirst.lean#L36)
* [`Space.Tidal.Sight.first`](../ThreeBody/SpatialSightFirst.lean#L39)
* [`Space.Tidal.Sight.second_margin`](../ThreeBody/SpatialSightSecond.lean#L33)
* [`Space.Tidal.Sight.second`](../ThreeBody/SpatialSightSecond.lean#L36)

## Local maxima and minima of actual distances

* [`Space.Tidal.Sight.interior_maximum`](../ThreeBody/SpatialSightTurns.lean#L34)
* [`Space.Tidal.Sight.turns`](../ThreeBody/SpatialSightTurns.lean#L47)
* [`Space.Tidal.Sight.continuous`](../ThreeBody/SpatialSightRecord.lean#L35)
* [`Space.Tidal.Sight.Repeated.record`](../ThreeBody/SpatialSightRecord.lean#L42)
