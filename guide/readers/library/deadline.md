<a name="could-a-collapse-still-be-ahead"></a>

# Time bounds for total collision

[Index](../INDEX.md) · [Results](../LIMITS.md) · [Verification](../../CHECKING.md)

Take three distinct initial positions and arbitrary velocities. The sign of the energy in the centre-of-mass frame determines which bounds apply. A binary collision continued according to the specified rule need not terminate the motion.

<a name="how-soon-could-all-three-bodies-meet"></a>

## [Nonnegative energy](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/PositiveTime.md)

Any future total collision lies between two times determined by the initial data. Homothetic contraction attains the lower bound. The equilateral binding inequality gives the upper one. Existence of a collision is a separate condition.

[`dates`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/RadialSeriesDates.lean#L44) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-collapse-time-bounds) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditPositiveTime.md) · [`ThreeBody.RadialSeriesDates`](../../CHECKING.md#checking-one-main-theorem)

<a name="can-one-forecast-rule-out-every-future-triple-collision"></a>

## [Exclusion by continuation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Future.md)

At zero or positive energy, certified continuation through the upper time bound excludes all future total collisions. The continuation criterion alone requires reaching that bound.

[`fourth_test`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialPositiveTest.lean#L63) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#testing-the-whole-future) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditFuture.md) · [`ThreeBody.SpatialPositiveTest`](../../CHECKING.md#checking-one-main-theorem)

<a name="do-the-bodies-meet-at-the-earliest-possible-time"></a>

## [Equality at the lower bound](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Endpoint.md)

Proportionality tests on the initial positions, velocities and accelerations characterize equality. Two zero-energy launches have the same lower bound 2/3. One attains it and the other has a complete future.

[`impact_iff`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialEndpointDecision.lean#L37) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#testing-the-earliest-date) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditEndpoint.md) · [`ThreeBody.SpatialEndpointDecision`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-early-could-all-three-bodies-collide"></a>

## [Negative energy](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/RadialTime.md)

The launch gives a lower bound for the first possible total collision, with an equality test using the initial positions, velocities and forces. Failure of that test leaves later collapse possible.

[`first_deadline`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialRadialInterval.lean#L74) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-radial-time) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditRadialTime.md) · [`ThreeBody.SpatialRadialInterval`](../../CHECKING.md#checking-one-main-theorem)

<a name="can-three-bodies-meet-if-they-start-by-moving-apart"></a>

## [Initial expansion followed by collapse](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/RadialLaunches.md)

In an equilateral example with masses 1, 2 and 5, the expanding homothetic motion turns and collapses. Reversing the initial velocities preserves energy and changes the collapse time.

[`inwards`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/UnitNegative.lean#L95) · [`ThreeBody.UnitNegative`](../../CHECKING.md#checking-one-main-theorem)

<a name="can-a-calculation-tell-triple-collapse-from-a-very-close-pass"></a>

## [A near collapse with complete future](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/NearCollapse.md)

All three distances can lie between four and five millionths at a specified time in a motion with complete future. The proof controls perturbations of an exact homothetic collapse.

[`million`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTripleLimitExample.lean#L55) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditNearCollapse.md) · [`ThreeBody.SpatialTripleLimitExample`](../../CHECKING.md#checking-one-main-theorem)
