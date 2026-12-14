# Permanent escape for Burrau’s Pythagorean triangle

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[Orbit and proof](Burrau.md) · [Independent short computation](../checks/burrau/README.md)

This list covers the **conditional proof**. [`classical_orbit`](../ThreeBody/SpatialBurrauClassical.lean) assumes successful evaluation of a rational test on a finite list. The [Lean reader](../RunBurrau.lean) evaluates that test at runtime. The [full kernel proof](Kernel.md) uses a different representation of the steps and gives an [all-time theorem with no numerical hypothesis](../BurrauKernel.lean#L163).

## Reading the orbit certificate

* [`Space.Newton.Burrau.step_ok`](../ThreeBody/SpaceNewtonBurrauScan.lean#L35)
* [`Space.Newton.Burrau.fits_ok`](../ThreeBody/SpaceNewtonBurrauScan.lean#L42)
* [`Space.Newton.Burrau.model_ok`](../ThreeBody/SpaceNewtonBurrauTest.lean#L38)
* [`Space.Newton.Burrau.noise_nonneg`](../ThreeBody/SpaceNewtonBurrauTest.lean#L41)
* [`Space.Newton.Burrau.nearby`](../ThreeBody/SpaceNewtonBurrauTest.lean#L43)
* [`Space.Newton.Burrau.at_launch`](../ThreeBody/SpaceNewtonBurrauTest.lean#L50)
* [`Space.Newton.Burrau.prefix_ok`](../ThreeBody/SpaceNewtonBurrauWalk.lean#L26)
* [`Space.Newton.Burrau.accept_ok`](../ThreeBody/SpaceNewtonBurrauWalk.lean#L49)
* [`Space.Newton.Burrau.orbit`](../ThreeBody/SpaceNewtonBurrauWalk.lean#L61)

## The four tests at the exit

* [`Space.Newton.Burrau.ray_bounds`](../ThreeBody/SpaceNewtonBurrauVectors.lean#L30)
* [`Space.Newton.Burrau.q_box`](../ThreeBody/SpaceNewtonBurrauTerminal.lean#L22)
* [`Space.Newton.Burrau.v_box`](../ThreeBody/SpaceNewtonBurrauTerminal.lean#L44)
* [`Space.Newton.Burrau.pair_control`](../ThreeBody/SpaceNewtonBurrauBounds.lean#L24)
* [`Space.Newton.Burrau.outer_control`](../ThreeBody/SpaceNewtonBurrauBounds.lean#L35)
* [`Space.Newton.Burrau.outward`](../ThreeBody/SpaceNewtonBurrauBounds.lean#L52)
* [`Space.Newton.Burrau.turning`](../ThreeBody/SpaceNewtonBurrauBounds.lean#L61)
* [`Space.Newton.Burrau.terminal_exit`](../ThreeBody/SpaceNewtonBurrauFinish.lean#L23)
* [`Space.Newton.Burrau.certified`](../ThreeBody/SpaceNewtonBurrauFinish.lean#L34)
* [`Space.Newton.Burrau.tube`](../ThreeBody/SpaceNewtonBurrauFinish.lean#L43)

## The geometry of the escaping triangle

* [`Space.Burrau.third`](../ThreeBody/SpatialBurrauData.lean#L43)
* [`Space.Burrau.Corridor.bounds`](../ThreeBody/SpatialBurrauData.lean#L57)
* [`Space.Burrau.Corridor.apart`](../ThreeBody/SpatialBurrauData.lean#L63)
* [`Space.Burrau.Corridor.regular`](../ThreeBody/SpatialBurrauData.lean#L67)
* [`Space.Burrau.energy`](../ThreeBody/SpatialBurrauData.lean#L70)
* [`Space.Burrau.abs_det`](../ThreeBody/SpatialBurrauRadius.lean#L20)
* [`Space.Burrau.det_square`](../ThreeBody/SpatialBurrauRadius.lean#L28)
* [`Space.Burrau.relative_energy`](../ThreeBody/SpatialBurrauRadius.lean#L38)
* [`Space.Burrau.kinetic`](../ThreeBody/SpatialBurrauRadius.lean#L44)
* [`Space.Burrau.energy_bound`](../ThreeBody/SpatialBurrauRadius.lean#L48)
* [`Space.Burrau.radius`](../ThreeBody/SpatialBurrauRadius.lean#L63)
* [`Space.Burrau.Departing.corridor`](../ThreeBody/SpatialBurrauRadius.lean#L80)
* [`Space.Burrau.inner_law`](../ThreeBody/SpatialBurrauForce.lean#L22)
* [`Space.Burrau.outer_law`](../ThreeBody/SpatialBurrauForce.lean#L27)
* [`Space.Burrau.Corridor.outer_force`](../ThreeBody/SpatialBurrauForce.lean#L33)
* [`Space.Burrau.Corridor.tidal`](../ThreeBody/SpatialBurrauForce.lean#L46)
* [`Space.Burrau.spin_rate`](../ThreeBody/SpatialBurrauForce.lean#L56)
* [`Space.Burrau.Corridor.torque`](../ThreeBody/SpatialBurrauForce.lean#L62)
* [`Space.Burrau.pair_deriv`](../ThreeBody/SpatialBurrauRates.lean#L20)
* [`Space.Burrau.away_deriv`](../ThreeBody/SpatialBurrauRates.lean#L26)
* [`Space.Burrau.coord_deriv`](../ThreeBody/SpatialBurrauRates.lean#L33)
* [`Space.Burrau.turn_deriv`](../ThreeBody/SpatialBurrauRates.lean#L37)
* [`Space.Burrau.scalar_deriv`](../ThreeBody/SpatialBurrauRates.lean#L45)
* [`Space.Burrau.pair_cont`](../ThreeBody/SpatialBurrauRates.lean#L50)
* [`Space.Burrau.away_cont`](../ThreeBody/SpatialBurrauRates.lean#L53)

## Permanent escape

* [`Space.Burrau.increase`](../ThreeBody/SpatialBurrauTail.lean#L22)
* [`Space.Burrau.lower`](../ThreeBody/SpatialBurrauTail.lean#L38)
* [`Space.Burrau.travel`](../ThreeBody/SpatialBurrauTail.lean#L53)
* [`Space.Burrau.Stretch.restrict`](../ThreeBody/SpatialBurrauSpin.lean#L31)
* [`Space.Burrau.Stretch.change`](../ThreeBody/SpatialBurrauSpin.lean#L36)
* [`Space.Burrau.Stretch.rotation`](../ThreeBody/SpatialBurrauSpin.lean#L50)
* [`Space.Burrau.Stretch.inside`](../ThreeBody/SpatialBurrauSpin.lean#L55)
* [`Space.Burrau.forward_unit`](../ThreeBody/SpatialBurrauProgress.lean#L20)
* [`Space.Burrau.projected`](../ThreeBody/SpatialBurrauProgress.lean#L31)
* [`Space.Burrau.Stretch.push`](../ThreeBody/SpatialBurrauProgress.lean#L36)
* [`Space.Burrau.Stretch.progress`](../ThreeBody/SpatialBurrauProgress.lean#L44)
* [`Space.Burrau.closed`](../ThreeBody/SpatialBurrauContinue.lean#L22)
* [`Space.Burrau.Stretch.extend`](../ThreeBody/SpatialBurrauContinue.lean#L38)
* [`Space.Burrau.Launch.continue`](../ThreeBody/SpatialBurrauContinue.lean#L56)
* [`Space.Burrau.Launch.unbounded`](../ThreeBody/SpatialBurrauForever.lean#L20)
* [`Space.Burrau.Launch.forever`](../ThreeBody/SpatialBurrauForever.lean#L36)
* [`Space.Burrau.Launch.escape`](../ThreeBody/SpatialBurrauForever.lean#L52)

## The Pythagorean orbit

* [`Space.Burrau.rest_center`](../ThreeBody/SpatialBurrauRest.lean#L21)
* [`Space.Burrau.rest_rewind`](../ThreeBody/SpatialBurrauRest.lean#L24)
* [`Space.Burrau.rest_reflect`](../ThreeBody/SpatialBurrauRest.lean#L32)
* [`Space.Burrau.to_departure`](../ThreeBody/SpatialBurrauJoin.lean#L23)
* [`Space.Burrau.at_rest`](../ThreeBody/SpatialBurrauJoin.lean#L26)
* [`Space.Burrau.attach`](../ThreeBody/SpatialBurrauJoin.lean#L35)
* [`Space.Burrau.Ejection.all`](../ThreeBody/SpatialBurrauJoin.lean#L43)
* [`Space.Burrau.from_rest`](../ThreeBody/SpatialBurrauJoin.lean#L53)
* [`Space.Burrau.Ejection.both`](../ThreeBody/SpatialBurrauJoin.lean#L60)
* [`Space.Burrau.two_tails`](../ThreeBody/SpatialBurrauPythagorean.lean#L22)
* [`Space.Burrau.bounded`](../ThreeBody/SpatialBurrauPythagorean.lean#L30)
* [`Space.Burrau.pythagorean`](../ThreeBody/SpatialBurrauPythagorean.lean#L44)
* [`Space.Burrau.Rectangles.exit`](../ThreeBody/SpatialBurrauRectangles.lean#L35)
* [`Space.Burrau.of_rectangles`](../ThreeBody/SpatialBurrauRectangles.lean#L45)
* [`Space.Burrau.smooth`](../ThreeBody/SpatialBurrauOrdinary.lean#L27)
* [`Space.Burrau.Solves.agree`](../ThreeBody/SpatialBurrauOrdinary.lean#L33)
* [`Space.Burrau.classical_orbit`](../ThreeBody/SpatialBurrauClassical.lean#L25)
