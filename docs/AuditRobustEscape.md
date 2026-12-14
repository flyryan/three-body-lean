# Escape from a neighborhood of Burrau’s triangle

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[Physical statement](Burrau.md#what-changes-if-the-launch-is-imperfect) · [Numerical hypothesis](AuditBurrau.md)

[`Burrau.robust`](../ThreeBody/SpatialBurrauRobust.lean) uses the conditional runtime check to cover radius $`2^{-1300}`$ per component. [`Burrau.Permanent`](../ThreeBody/SpatialBurrauPermanent.lean) gives the physical conclusions. The [closed kernel proof](../BurrauKernel.lean#L124) covers $`2^{-1200}`$ per component. The [wider test](Early.md) uses an external calculation for $`2^{-55}`$.

## A quantitative velocity limit

* [`Space.Burrau.displacement`](../ThreeBody/SpatialBurrauDisplacement.lean#L25)
* [`Space.Burrau.limit_control`](../ThreeBody/SpatialBurrauDisplacement.lean#L57)
* [`Space.Burrau.remaining`](../ThreeBody/SpatialBurrauVelocity.lean#L23)
* [`Space.Burrau.horizon_clock`](../ThreeBody/SpatialBurrauVelocity.lean#L32)
* [`Space.Burrau.inverse_tail`](../ThreeBody/SpatialBurrauVelocity.lean#L38)
* [`Space.Burrau.Launch.velocity_limit`](../ThreeBody/SpatialBurrauVelocity.lean#L47)
* [`Space.Burrau.inverse_square_tail`](../ThreeBody/SpatialBurrauTurnLimit.lean#L20)
* [`Space.Burrau.Launch.spin_limit`](../ThreeBody/SpatialBurrauTurnLimit.lean#L32)
* [`Space.Burrau.Launch.track`](../ThreeBody/SpatialBurrauTrack.lean#L22)

## Reversing the initial velocities

* [`Space.Burrau.flip_energy`](../ThreeBody/SpatialBurrauReverse.lean#L20)
* [`Space.Burrau.flip_center`](../ThreeBody/SpatialBurrauReverse.lean#L26)
* [`Space.Burrau.flip_start`](../ThreeBody/SpatialBurrauReverse.lean#L30)
* [`Space.Burrau.flip_future`](../ThreeBody/SpatialBurrauReverse.lean#L38)

## A box of moving spatial launches

* [`Space.Burrau.noise_small`](../ThreeBody/SpatialBurrauPerturb.lean#L23)
* [`Space.Burrau.Nearby.neg`](../ThreeBody/SpatialBurrauPerturb.lean#L37)
* [`Space.Burrau.Nearby.base`](../ThreeBody/SpatialBurrauPerturb.lean#L41)
* [`Space.Burrau.Nearby.ordinary`](../ThreeBody/SpatialBurrauPerturb.lean#L44)
* [`Space.Burrau.Nearby.at_launch`](../ThreeBody/SpatialBurrauPerturb.lean#L50)
* [`Space.Burrau.component_bounds`](../ThreeBody/SpatialBurrauPerturb.lean#L59)
* [`Space.Burrau.extended_side`](../ThreeBody/SpatialBurrauPerturb.lean#L66)
* [`Space.Burrau.Nearby.slow`](../ThreeBody/SpatialBurrauBinding.lean#L20)
* [`Space.Burrau.Nearby.binding`](../ThreeBody/SpatialBurrauBinding.lean#L32)
* [`Space.Burrau.Nearby.energy`](../ThreeBody/SpatialBurrauBinding.lean#L48)
* [`Space.Burrau.regular_motion`](../ThreeBody/SpatialBurrauMoving.lean#L25)
* [`Space.Burrau.Moving.agree`](../ThreeBody/SpatialBurrauMoving.lean#L31)
* [`Space.Burrau.ReachesBox.specialize`](../ThreeBody/SpatialBurrauBoth.lean#L34)
* [`Space.Burrau.test_reaches`](../ThreeBody/SpatialBurrauBoth.lean#L37)
* [`Space.Burrau.Reaches.launch`](../ThreeBody/SpatialBurrauBoth.lean#L42)
* [`Space.Burrau.Reaches.forward`](../ThreeBody/SpatialBurrauBoth.lean#L47)
* [`Space.Burrau.Reaches.both`](../ThreeBody/SpatialBurrauBoth.lean#L59)

## Final state and robust escape

* [`Space.Burrau.decompose`](../ThreeBody/SpatialBurrauEnergyLimit.lean#L24)
* [`Space.Burrau.Launch.outer_limits`](../ThreeBody/SpatialBurrauEnergyLimit.lean#L33)
* [`Space.Burrau.Launch.energy_limit`](../ThreeBody/SpatialBurrauEnergyLimit.lean#L47)
* [`Space.Burrau.Reaches.permanent`](../ThreeBody/SpatialBurrauPermanent.lean#L42)
* [`Space.Burrau.ReachesBox.permanent`](../ThreeBody/SpatialBurrauRobust.lean#L22)
* [`Space.Burrau.exact_release`](../ThreeBody/SpatialBurrauRobust.lean#L27)
* [`Space.Burrau.robust`](../ThreeBody/SpatialBurrauRobust.lean#L38)
* [`Space.Burrau.permanent_orbit`](../ThreeBody/SpatialBurrauRobust.lean#L49)
