# Could a collapse still be ahead?

[All questions](../INDEX.md) · [Short explanation](../LIMITS.md) · [How to check](../../CHECKING.md)

At nonnegative energy any triple collapse has a deadline fixed by the launch. A verified path through that deadline rules collapse out. The proof bounds the change in the mass-weighted size. A near miss can place all three distances below five millionths, so looking for a very small triangle alone is unreliable.

## [How soon could all three bodies meet?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/PositiveTime.md)

At nonnegative energy, pure contraction sets an earliest possible meeting. Comparing binding with the equilateral shape gives the last possible date. Having a time window does not guarantee a meeting.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/RadialSeriesDates.lean#L44) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-collapse-time-bounds) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditPositiveTime.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `dates` and replay its imports.

1. `lake build ThreeBody.RadialSeriesDates`
2. `lake env leanchecker --fresh ThreeBody.RadialSeriesDates`

</details>

## [Can one forecast rule out every future triple collision?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Future.md)

At zero or positive energy, a verified forecast through the deadline excludes every future triple collision. Running out of computing time before the deadline settles nothing.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialPositiveTest.lean#L63) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#testing-the-whole-future) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditFuture.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `fourth_test` and replay its imports.

1. `lake build ThreeBody.SpatialPositiveTest`
2. `lake env leanchecker --fresh ThreeBody.SpatialPositiveTest`

</details>

## [Do the bodies meet at the earliest possible time?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Endpoint.md)

Two zero-energy launches have the same lower bound of 2/3 on the time of a triple collision. One reaches it. The other keeps going. Comparing the initial velocities and accelerations with the positions decides equality.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialEndpointDecision.lean#L37) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#testing-the-earliest-date) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditEndpoint.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `impact_iff` and replay its imports.

1. `lake build ThreeBody.SpatialEndpointDecision`
2. `lake env leanchecker --fresh ThreeBody.SpatialEndpointDecision`

</details>

## [How early could all three bodies collide?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/RadialTime.md)

At negative energy the starting data give a first deadline. A proportionality test on positions, velocities and forces decides equality. Missing that deadline leaves later collapse possible.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialRadialInterval.lean#L74) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-radial-time) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditRadialTime.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `first_deadline` and replay its imports.

1. `lake build ThreeBody.SpatialRadialInterval`
2. `lake env leanchecker --fresh ThreeBody.SpatialRadialInterval`

</details>

## [Can three bodies meet if they start by moving apart?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/RadialLaunches.md)

For an equilateral triangle with masses 1, 2 and 5, reversing all launch velocities can preserve energy and change the time of collapse. The outward launch turns back before meeting.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/UnitNegative.lean#L95)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `inwards` and replay its imports.

1. `lake build ThreeBody.UnitNegative`
2. `lake env leanchecker --fresh ThreeBody.UnitNegative`

</details>

## [Can a calculation tell triple collapse from a very close pass?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/NearCollapse.md)

All three distances can lie between four and five millionths at a specified time in a system with a complete future. Bounds on a perturbed fall explain why tiny size alone cannot certify collapse.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTripleLimitExample.lean#L55) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditNearCollapse.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `million` and replay its imports.

1. `lake build ThreeBody.SpatialTripleLimitExample`
2. `lake env leanchecker --fresh ThreeBody.SpatialTripleLimitExample`

</details>
