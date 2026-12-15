# The spacing of collision velocities and the two sides of the limiting launch

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[The result and proof guide](Spacing.md) define the speed and energy families, the exact constants and the possible limits for the smallest separation.

## The radius and the phase through contact

* [`Space.Tidal.Shooting.Slow.Spacing.pairing_identity`](../ThreeBody/SpatialSpacingRadial.lean#L26)
* [`Space.Tidal.Shooting.Slow.Spacing.vector_small`](../ThreeBody/SpatialSpacingRadial.lean#L41)
* [`Space.Tidal.Shooting.Slow.Spacing.radial_change`](../ThreeBody/SpatialSpacingRadial.lean#L47)
* [`Space.Tidal.Shooting.Slow.Spacing.amp`](../ThreeBody/SpatialSpacingSine.lean#L24)
* [`Space.Tidal.Shooting.Slow.Spacing.wedge`](../ThreeBody/SpatialSpacingSine.lean#L30)
* [`Space.Tidal.Shooting.Slow.Spacing.phase_error`](../ThreeBody/SpatialSpacingSine.lean#L36)
* [`Space.Tidal.Shooting.Slow.Spacing.phase_bound`](../ThreeBody/SpatialSpacingPhase.lean#L23)
* [`Space.Tidal.Shooting.Slow.Spacing.tick_error`](../ThreeBody/SpatialSpacingPhase.lean#L47)

## Comparing a single swing for two launches

* [`Space.Tidal.Shooting.Slow.Spacing.duration`](../ThreeBody/SpatialSpacingError.lean#L23)
* [`Space.Tidal.Shooting.Slow.Spacing.lower`](../ThreeBody/SpatialSpacingError.lean#L29)
* [`Space.Tidal.Shooting.Slow.Spacing.upper`](../ThreeBody/SpatialSpacingError.lean#L33)
* [`Space.Tidal.Shooting.Slow.Spacing.shift_price`](../ThreeBody/SpatialSpacingError.lean#L39)
* [`Space.Tidal.Shooting.Slow.Spacing.shift`](../ThreeBody/SpatialSpacingError.lean#L51)
* [`Space.Tidal.Shooting.Slow.Spacing.price`](../ThreeBody/SpatialSpacingTransfer.lean#L23)
* [`Space.Tidal.Shooting.Slow.Spacing.turn`](../ThreeBody/SpatialSpacingTransfer.lean#L43)
* [`Space.Tidal.Shooting.Slow.Spacing.swing_bound`](../ThreeBody/SpatialSpacingTransfer.lean#L53)
* [`Space.Tidal.Shooting.Slow.Spacing.compare`](../ThreeBody/SpatialSpacingCycle.lean#L25)
* [`Space.Tidal.Shooting.Slow.Spacing.swing_eq`](../ThreeBody/SpatialSpacingCycle.lean#L42)
* [`Space.Tidal.Shooting.Slow.Spacing.count`](../ThreeBody/SpatialSpacingCycle.lean#L46)
* [`Space.Tidal.Shooting.Slow.Spacing.short_error`](../ThreeBody/SpatialSpacingCycle.lean#L51)
* [`Space.Tidal.Shooting.Slow.Spacing.replacement`](../ThreeBody/SpatialSpacingCycle.lean#L62)

## The periodic contribution to the torque

* [`Space.Tidal.Shooting.Slow.Spacing.calendar`](../ThreeBody/SpatialSpacingCalendar.lean#L26)
* [`Space.Tidal.Shooting.Slow.Spacing.step`](../ThreeBody/SpatialSpacingCalendar.lean#L42)
* [`Space.Tidal.Shooting.Slow.Spacing.samples`](../ThreeBody/SpatialSpacingCalendar.lean#L51)
* [`Space.Tidal.Shooting.Slow.Spacing.oscillates`](../ThreeBody/SpatialSpacingCalendar.lean#L60)
* [`Space.Tidal.Shooting.Slow.Spacing.slow`](../ThreeBody/SpatialSpacingBalance.lean#L23)
* [`Space.Tidal.Shooting.Slow.Spacing.balance_rate`](../ThreeBody/SpatialSpacingBalance.lean#L46)
* [`Space.Tidal.Shooting.Slow.Spacing.sum_cubes`](../ThreeBody/SpatialSpacingBalance.lean#L54)
* [`Space.Tidal.Shooting.Slow.Spacing.ratio_time`](../ThreeBody/SpatialSpacingCubic.lean#L23)
* [`Space.Tidal.Shooting.Slow.Spacing.cubic`](../ThreeBody/SpatialSpacingCubic.lean#L36)
* [`Space.Tidal.Shooting.Slow.Spacing.increment_limit`](../ThreeBody/SpatialSpacingCubic.lean#L53)
* [`Space.Tidal.Shooting.Slow.Spacing.primitive_cycle`](../ThreeBody/SpatialSpacingVector.lean#L26)
* [`Space.Tidal.Shooting.Slow.Spacing.orbit_derivative`](../ThreeBody/SpatialSpacingVector.lean#L30)
* [`Space.Tidal.Shooting.Slow.Spacing.vector_increment`](../ThreeBody/SpatialSpacingVector.lean#L38)
* [`Space.Tidal.Shooting.Slow.Spacing.axis_limit`](../ThreeBody/SpatialSpacingGain.lean#L25)
* [`Space.Tidal.Shooting.Slow.Spacing.orientation`](../ThreeBody/SpatialSpacingGain.lean#L29)
* [`Space.Tidal.Shooting.Slow.Spacing.torque_gain`](../ThreeBody/SpatialSpacingGain.lean#L39)
* [`Space.Tidal.Shooting.Slow.Spacing.scaled_gain`](../ThreeBody/SpatialSpacingGain.lean#L54)

## The exact spacing between consecutive collisions

* [`Space.Tidal.Shooting.Slow.Spacing.slope_limit`](../ThreeBody/SpatialSpacingAdjacent.lean#L26)
* [`Space.Tidal.Shooting.Slow.Spacing.rise`](../ThreeBody/SpatialSpacingAdjacent.lean#L35)
* [`Space.Tidal.Shooting.Slow.Spacing.slope_lower`](../ThreeBody/SpatialSpacingAdjacent.lean#L40)
* [`Space.Tidal.Shooting.Slow.Spacing.divided`](../ThreeBody/SpatialSpacingAdjacent.lean#L43)
* [`Space.Tidal.Shooting.Slow.Spacing.separation`](../ThreeBody/SpatialSpacingAdjacent.lean#L53)
* [`Space.Tidal.Shooting.Slow.Spacing.positive_width`](../ThreeBody/SpatialSpacingLaws.lean#L25)
* [`Space.Tidal.Shooting.Slow.Spacing.from_orbit`](../ThreeBody/SpatialSpacingLaws.lean#L35)
* [`Space.Tidal.Shooting.Slow.Spacing.exists_constant`](../ThreeBody/SpatialSpacingLaws.lean#L53)

## The smallest distance within each interval

* [`Space.Tidal.Shooting.Slow.Spacing.distances`](../ThreeBody/SpatialSpacingPosition.lean#L25)
* [`Space.Tidal.Shooting.Slow.Spacing.in_interval`](../ThreeBody/SpatialSpacingPosition.lean#L31)
* [`Space.Tidal.Shooting.Slow.Spacing.in_domain`](../ThreeBody/SpatialSpacingPosition.lean#L37)
* [`Space.Tidal.Shooting.Slow.Spacing.margin_between`](../ThreeBody/SpatialSpacingPosition.lean#L43)
* [`Space.Tidal.Shooting.Slow.Spacing.safe`](../ThreeBody/SpatialSpacingPosition.lean#L51)
* [`Space.Tidal.Shooting.Slow.Spacing.converges`](../ThreeBody/SpatialSpacingPosition.lean#L60)
* [`Space.Tidal.Shooting.Slow.Spacing.multiplier_exact`](../ThreeBody/SpatialSpacingSixth.lean#L26)
* [`Space.Tidal.Shooting.Slow.Spacing.multiplier_limit`](../ThreeBody/SpatialSpacingSixth.lean#L35)
* [`Space.Tidal.Shooting.Slow.Spacing.sixth`](../ThreeBody/SpatialSpacingSixth.lean#L53)
* [`Space.Tidal.Shooting.Slow.Spacing.squared_width`](../ThreeBody/SpatialSpacingProfile.lean#L24)
* [`Space.Tidal.Shooting.Slow.Spacing.lower_offset`](../ThreeBody/SpatialSpacingProfile.lean#L30)
* [`Space.Tidal.Shooting.Slow.Spacing.offset_inside`](../ThreeBody/SpatialSpacingProfile.lean#L38)
* [`Space.Tidal.Shooting.Slow.Spacing.profile`](../ThreeBody/SpatialSpacingProfile.lean#L47)
* [`Space.Tidal.Shooting.Slow.Spacing.midpoint`](../ThreeBody/SpatialSpacingProfile.lean#L62)
* [`Space.Tidal.Shooting.Slow.Spacing.bound_sequence`](../ThreeBody/SpatialSpacingEnvelope.lean#L24)
* [`Space.Tidal.Shooting.Slow.Spacing.interval_upper`](../ThreeBody/SpatialSpacingEnvelope.lean#L38)
* [`Space.Tidal.Shooting.Slow.Spacing.right_bound`](../ThreeBody/SpatialSpacingEnvelope.lean#L54)

## All limiting values, including rational launches

* [`Space.Tidal.Shooting.Slow.Spacing.rational_place`](../ThreeBody/SpatialSpacingRational.lean#L23)
* [`Space.Tidal.Shooting.Slow.Spacing.rational_series`](../ThreeBody/SpatialSpacingRational.lean#L40)
* [`Space.Tidal.Shooting.Slow.Spacing.upper_cluster`](../ThreeBody/SpatialSpacingCluster.lean#L32)
* [`Space.Tidal.Shooting.Slow.Spacing.rational_cluster`](../ThreeBody/SpatialSpacingCluster.lean#L53)
* [`Space.Tidal.Shooting.Slow.Spacing.left_regular`](../ThreeBody/SpatialSpacingSides.lean#L25)
* [`Space.Tidal.Shooting.Slow.Spacing.left_limit`](../ThreeBody/SpatialSpacingSides.lean#L32)
* [`Space.Tidal.Shooting.Slow.Spacing.right_limit`](../ThreeBody/SpatialSpacingSides.lean#L45)

## The two sides of the tuned launch

* [`Space.Tidal.Shooting.Slow.Spacing.fourth`](../ThreeBody/SpatialSpacingRelative.lean#L27)
* [`Space.Tidal.Shooting.Slow.Spacing.relative`](../ThreeBody/SpatialSpacingRelative.lean#L45)
* [`Space.Tidal.Shooting.Slow.Spacing.description`](../ThreeBody/SpatialSpacingResults.lean#L42)
* [`Space.Tidal.Shooting.Slow.Spacing.asymmetry`](../ThreeBody/SpatialSpacingResults.lean#L57)
* [`Space.Tidal.Shooting.Slow.Spacing.fixed_speed`](../ThreeBody/SpatialSpacingResults.lean#L61)
* [`Space.Tidal.Shooting.Slow.Spacing.fixed_energy`](../ThreeBody/SpatialSpacingResults.lean#L64)
