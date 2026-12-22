<a name="could-the-minimum-gap-be-zero-and-never-occur"></a>

# Near misses and exact collisions

[Index](../INDEX.md) · [Results](../PASSES.md) · [Verification](../../CHECKING.md)

A bounded pair in an escaping triple can have zero limiting angular momentum and a positive separation at every finite time. The remaining torque sets the scale of the small distances. In the specified launch family, distinct initial velocities select successive collisions.

<a name="infinitely-many-near-misses-without-a-collision"></a>

## [A zero infimum attained at no time](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/NearMisses.md)

On the selected trajectory the local minimum distances are asymptotic to a positive constant times 1/t⁴. No pair collides. Rounding the initial velocity need not preserve this conclusion.

[`unit`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAverageExample.lean#L65) · [`ThreeBody.SpatialAverageExample`](../../CHECKING.md#checking-one-main-theorem)

<a name="infinitely-many-near-misses-at-fixed-energy-and-angular-momentum"></a>

## [Prescribed integrals](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Integrals.md)

For arbitrary positive masses and any real energy one can prescribe the angular momentum while the pair misses indefinitely by distances tending to zero. The constructions include spatial motions for nonzero angular momentum and planar motions including zero angular momentum.

[`levels`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAverageLevels.lean#L50) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditIntegrals.md) · [`ThreeBody.SpatialAverageLevels`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-the-initial-gap-affects-the-closest-passes"></a>

## [Dependence on initial separation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/GapScale.md)

At fixed masses, energy and angular momentum the coefficient of 1/t⁴ can be arbitrarily small. Upper and lower bounds in the construction scale as the seventh power of the initial binary separation.

[`planar_gap`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAverageGaps.lean#L30) · [`ThreeBody.SpatialAverageGaps`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-the-angle-of-escape-controls-the-closest-passes"></a>

## [The leading tidal term](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Torque.md)

For a limiting rectilinear binary, an escape direction neither parallel nor perpendicular to the limiting axis gives a nonzero leading torque coefficient and excludes sufficiently late collisions. The exceptional directions require further analysis.

[`sharp`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAverageSharp.lean#L39) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditTorque.md) · [`ThreeBody.SpatialAverageSharp`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-a-collision-turns-into-a-near-miss"></a>

## [Perturbing a symmetric collision](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Axis.md)

In the axial family zero transverse velocity gives repeated collisions. A small nonzero transverse velocity produces positive clearance comparable to its square, by conservation of the axial component of angular momentum.

[`window`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAxisThreshold.lean#L50) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditAxis.md) · [`ThreeBody.SpatialAxisThreshold`](../../CHECKING.md#checking-one-main-theorem)

<a name="the-sideways-velocity-for-infinitely-many-near-misses"></a>

## [Uniqueness of the limiting velocity choice](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Tuning.md)

For each outward speed p ≥ 1, the limiting signed angular momentum is strictly increasing with the initial transverse velocity and has a unique zero on [−0.01, 0.01].

[`at_speed`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutLinkUnique.lean#L52) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditTuning.md) · [`ThreeBody.SpaceFlyoutLinkUnique`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-a-small-change-in-launch-velocity-changes-the-closest-approach"></a>

## [Sensitivity of the limiting gap](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Sensitivity.md)

At fixed outward speed the derivative of the limiting angular momentum determines the coefficient of the quadratic dependence of the limiting gap on detuning.

[`fixed_speed`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSmoothResults.lean#L47) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSensitivity.md) · [`ThreeBody.SpatialSmoothResults`](../../CHECKING.md#checking-one-main-theorem)

<a name="which-launches-produce-a-collision"></a>

## [One collision velocity per pass](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Collisions.md)

At fixed outward speed each numbered pass admits exactly one collision velocity in the allowed interval. That launch has no other future collision. The collision velocities decrease to the noncolliding critical velocity.

[`classification`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTuneResults.lean#L46) · [`ThreeBody.SpatialTuneResults`](../../CHECKING.md#checking-one-main-theorem)

<a name="which-pass-comes-closest"></a>

## [Which pass is closest?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Closest.md)

The minimum-distance curves distinguish a single minimizing pass, a tie between adjacent passes and an unattained infimum.

[`fixed_speed`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutStepsResult.lean#L70) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditClosest.md) · [`ThreeBody.SpaceFlyoutStepsResult`](../../CHECKING.md#checking-one-main-theorem)

<a name="which-way-did-we-miss-the-velocity"></a>

## [Different asymptotics on the two sides](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Spacing.md)

Below the critical velocity the minimum distance has a quadratic law. Above it the accumulating collision settings permit much smaller distances, including zero.

[`fixed_speed`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSpacingResults.lean#L61) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSpacing.md) · [`ThreeBody.SpatialSpacingResults`](../../CHECKING.md#checking-one-main-theorem)

<a name="when-do-the-closest-passes-begin-and-end"></a>

## [The first and last close visits](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Windows.md)

Approach the critical velocity from above. At a threshold equal to one quarter of that launch’s limiting minimum distance, the ratio of the last to first visit times tends to √3.

[`quarter`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialProfileQuarter.lean#L28) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditWindows.md) · [`ThreeBody.SpatialProfileQuarter`](../../CHECKING.md#checking-one-main-theorem)
