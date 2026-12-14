# The limiting ellipse and every direction around it

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[Statement and proof](Ellipse.md) · [Physical coordinates](Burrau.md) · [Other calculations](References.md#burraus-pythagorean-triangle)

This list includes the conditional application to a finite test. [`burrau_ellipse`](../BurrauKernel.lean#L181) supplies the [closed numerical proof](Kernel.md) and identifies all recurring positions, including for small out-of-plane perturbations.

## Angular momentum and eccentricity

* [`Space.Burrau.moment_norm`](../ThreeBody/SpatialBurrauConic.lean#L28)
* [`Space.Burrau.moment_le`](../ThreeBody/SpatialBurrauConic.lean#L33)
* [`Space.Burrau.moment_perp`](../ThreeBody/SpatialBurrauConic.lean#L38)
* [`Space.Burrau.moment_ecc`](../ThreeBody/SpatialBurrauConic.lean#L41)
* [`Space.Burrau.on_conic`](../ThreeBody/SpatialBurrauConic.lean#L47)
* [`Space.Burrau.ecc_energy`](../ThreeBody/SpatialBurrauConic.lean#L54)
* [`Space.Burrau.vector_rate`](../ThreeBody/SpatialBurrauConicRates.lean#L22)
* [`Space.Burrau.radial_rate`](../ThreeBody/SpatialBurrauConicRates.lean#L27)
* [`Space.Burrau.moment_rate`](../ThreeBody/SpatialBurrauConicRates.lean#L34)
* [`Space.Burrau.ecc_rate`](../ThreeBody/SpatialBurrauConicRates.lean#L55)
* [`Space.Burrau.radius_speed`](../ThreeBody/SpatialBurrauConicBounds.lean#L20)
* [`Space.Burrau.drift_le`](../ThreeBody/SpatialBurrauConicBounds.lean#L30)
* [`Space.Burrau.changes`](../ThreeBody/SpatialBurrauConicBounds.lean#L41)
* [`Space.Burrau.approaches_of_tide`](../ThreeBody/SpatialBurrauConicLimits.lean#L28)
* [`Space.Burrau.Stretch.pair_motion`](../ThreeBody/SpatialBurrauConicLimits.lean#L39)
* [`Space.Burrau.Stretch.element_rates`](../ThreeBody/SpatialBurrauConicLimits.lean#L46)
* [`Space.Burrau.Launch.elements`](../ThreeBody/SpatialBurrauConicLimits.lean#L55)
* [`Space.Burrau.h_component`](../ThreeBody/SpatialBurrauElliptic.lean#L31)
* [`Space.Burrau.Launch.pole_lower`](../ThreeBody/SpatialBurrauElliptic.lean#L34)
* [`Space.Burrau.Launch.final_identity`](../ThreeBody/SpatialBurrauElliptic.lean#L43)
* [`Space.Burrau.Launch.elliptic`](../ThreeBody/SpatialBurrauElliptic.lean#L53)

## Approach to a fixed ellipse

* [`Space.Burrau.Elliptic.pole_ne`](../ThreeBody/SpatialBurrauProjection.lean#L31)
* [`Space.Burrau.Elliptic.length_pos`](../ThreeBody/SpatialBurrauProjection.lean#L34)
* [`Space.Burrau.radial_scaling`](../ThreeBody/SpatialBurrauProjection.lean#L39)
* [`Space.Burrau.Elliptic.radial_lower`](../ThreeBody/SpatialBurrauProjection.lean#L43)
* [`Space.Burrau.Elliptic.radial_pos`](../ThreeBody/SpatialBurrauProjection.lean#L49)
* [`Space.Burrau.flat_part`](../ThreeBody/SpatialBurrauProjection.lean#L52)
* [`Space.Burrau.Elliptic.flat_perp`](../ThreeBody/SpatialBurrauProjection.lean#L55)
* [`Space.Burrau.Elliptic.point_mem`](../ThreeBody/SpatialBurrauProjection.lean#L59)
* [`Space.Burrau.Elliptic.same_height`](../ThreeBody/SpatialBurrauProjection.lean#L67)
* [`Space.Burrau.radial_lipschitz`](../ThreeBody/SpatialBurrauProjectBounds.lean#L22)
* [`Space.Burrau.Elliptic.flat_gap`](../ThreeBody/SpatialBurrauProjectBounds.lean#L31)
* [`Space.Burrau.Elliptic.point_gap`](../ThreeBody/SpatialBurrauProjectBounds.lean#L43)
* [`Space.Burrau.cross_xy`](../ThreeBody/SpatialBurrauShapeErrors.lean#L22)
* [`Space.Burrau.flatten_ne`](../ThreeBody/SpatialBurrauShapeErrors.lean#L26)
* [`Space.Burrau.delta_rectum`](../ThreeBody/SpatialBurrauShapeErrors.lean#L31)
* [`Space.Burrau.shape_errors`](../ThreeBody/SpatialBurrauShapeErrors.lean#L40)
* [`Space.Burrau.Elliptic.distance`](../ThreeBody/SpatialBurrauShapeErrors.lean#L58)
* [`Space.Burrau.Stretch.small_moment`](../ThreeBody/SpatialBurrauTracking.lean#L22)
* [`Space.Burrau.Launch.pointwise`](../ThreeBody/SpatialBurrauTracking.lean#L29)
* [`Space.Burrau.Launch.uniform`](../ThreeBody/SpatialBurrauTracking.lean#L48)

## Revisiting every direction

* [`Space.Burrau.branch_positive`](../ThreeBody/SpatialBurrauPhaseGap.lean#L26)
* [`Space.Burrau.branch_algebra`](../ThreeBody/SpatialBurrauPhaseGap.lean#L35)
* [`Space.Burrau.phase_rate`](../ThreeBody/SpatialBurrauPhaseGap.lean#L46)
* [`Space.Burrau.horiz_pos`](../ThreeBody/SpatialBurrauOrientedRay.lean#L25)
* [`Space.Burrau.Elliptic.horiz_pos`](../ThreeBody/SpatialBurrauOrientedRay.lean#L31)
* [`Space.Burrau.ray_coords`](../ThreeBody/SpatialBurrauOrientedRay.lean#L42)
* [`Space.Burrau.Elliptic.hit`](../ThreeBody/SpatialBurrauOrientedRay.lean#L55)
* [`Space.Burrau.horizontal_id`](../ThreeBody/SpatialBurrauRayRates.lean#L22)
* [`Space.Burrau.horizontal_cross`](../ThreeBody/SpatialBurrauRayRates.lean#L27)
* [`Space.Burrau.window_rate`](../ThreeBody/SpatialBurrauRayRates.lean#L32)
* [`Space.Burrau.window_branch`](../ThreeBody/SpatialBurrauRayRates.lean#L48)
* [`Space.Burrau.Launch.fixed_sign`](../ThreeBody/SpatialBurrauSweep.lean#L22)
* [`Space.Burrau.rate_lower`](../ThreeBody/SpatialBurrauSweep.lean#L36)
* [`Space.Burrau.Launch.sweep`](../ThreeBody/SpatialBurrauSweep.lean#L47)

## All and only the limiting positions

* [`Space.Burrau.Covers.enlarge`](../ThreeBody/SpatialBurrauWindows.lean#L28)
* [`Space.Burrau.Launch.follows`](../ThreeBody/SpatialBurrauWindows.lean#L40)
* [`Space.Burrau.Follows.converges`](../ThreeBody/SpatialBurrauWindows.lean#L53)
* [`Space.Burrau.closed_locus`](../ThreeBody/SpatialBurrauRevisited.lean#L27)
* [`Space.Burrau.Follows.exactly`](../ThreeBody/SpatialBurrauRevisited.lean#L33)
* [`Space.Burrau.Reaches.launched`](../ThreeBody/SpatialBurrauFinalEllipse.lean#L24)
* [`Space.Burrau.Reaches.ellipse`](../ThreeBody/SpatialBurrauFinalEllipse.lean#L37)
* [`Space.Burrau.ReachesBox.ellipse`](../ThreeBody/SpatialBurrauFinalEllipse.lean#L44)
* [`Space.Burrau.ellipse_orbit`](../ThreeBody/SpatialBurrauFinalEllipse.lean#L49)
* [`Space.Burrau.ellipse_rest`](../ThreeBody/SpatialBurrauFinalEllipse.lean#L59)
