# What can you certify at one snapshot?

[All questions](../INDEX.md) · [Short explanation](../ESCAPE.md) · [How to check](../../CHECKING.md)

Three equal masses lie on a line. One member of the closest pair can already be escaping. An outward-speed test must account for both attractions. With six comparisons, every sufficiently late snapshot passes in the case of linear escape and an inner distance bounded above and away from zero. Failure at one snapshot leaves the answer open.

## [When will permanent escape become recognizable?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Detection.md)

Observe once per unit of time. For linear escape with a pair confined between two positive distances, every sufficiently late observation passes six comparisons. One failure leaves the future open.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutRecognition.lean#L49)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `integer_iff` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutRecognition`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutRecognition`

</details>

## [Can a program recognize permanent escape from the launch alone?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Detector.md)

From rational launch data a search eventually confirms this particular type of escape whenever it happens. Outside that class, waiting for an affirmative answer can take forever.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutRational.lean#L86) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditDetector.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `escape_search` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutRational`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutRational`

</details>

## [The escaping body can start in the closest pair](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Work.md)

With unit masses a body only three quarters of a unit from a neighbor can already escape. Bounding both attractions together also controls the separation of the two that remain.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialEscapeWindows.lean#L61) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditWork.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `release` and replay its imports.

1. `lake build ThreeBody.SpatialEscapeWindows`
2. `lake env leanchecker --fresh ThreeBody.SpatialEscapeWindows`

</details>

## [Can one body escape while the other two keep colliding?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Bounded.md)

Drop the demand that the final pair avoid collisions. A five-comparison test can now recognize linear escape with bounded pair distance at every energy, including zero.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutPartition.lean#L119)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `bounded_search` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutPartition`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutPartition`

</details>

## [Escape when the other two bodies can collide](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Ejection.md)

A collinear release shows how one body can escape while the others collide repeatedly. The negative-energy test keeps controlling the departing body when the pair’s usual velocities become singular.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutHitReports.lean#L65)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `contrast` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutHitReports`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutHitReports`

</details>

## [What orbit is left when one body escapes?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Radial.md)

For linear escape with a bounded pair, a straight trip to contact and back can replace the usual limiting ellipse. Even then the comparison motion has a unique schedule.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutRadialBranch.lean#L53)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `classification` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutRadialBranch`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutRadialBranch`

</details>

## [A periodic orbit even when the escaper slows to zero](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SlowPair.md)

Let the escaping body slow toward zero speed while the other two stay bound. A fixed periodic comparison still predicts relative position with vanishing error, even through contacts.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombOrbitPrediction.lean#L79) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSlowPair.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `parabolic_elliptic` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutCoulombOrbitPrediction`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutCoulombOrbitPrediction`

</details>

## [Which escaping systems keep colliding?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Recurrence.md)

In the linear escape regime, changing the direction of a tiny velocity can break the symmetry needed for infinitely many contacts. The symmetry test needs escape established first.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombInitial.lean#L56) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditRecurrence.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `initial` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutCoulombInitial`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutCoulombInitial`

</details>

## [What do repeated collisions tell us about escape?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LateReturns.md)

At nonnegative energy, arbitrarily late contacts of one pair force the third body to escape at least linearly. A single impact gives no such guarantee.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombEscapeFromHits.lean#L60)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `escape` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutCoulombEscapeFromHits`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutCoulombEscapeFromHits`

</details>

## [Why repeated collisions force symmetry](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LongRange.md)

Late torque terms distinguish repeated collisions from arbitrarily deep misses and a positive late gap. An exact symmetry at launch distinguishes the collision case under the escape hypotheses.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombInitial.lean#L56)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `initial` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutCoulombInitial`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutCoulombInitial`

</details>
