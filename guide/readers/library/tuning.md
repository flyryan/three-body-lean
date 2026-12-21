# Could the minimum gap be zero and never occur?

[All questions](../INDEX.md) · [Short explanation](../PASSES.md) · [How to check](../../CHECKING.md)

One exact starting velocity makes the inner pair approach arbitrarily closely while always missing. The limiting angular momentum vanishes but the remaining torque is measurable at each late minimum. Changing that velocity can select a collision on an individual pass. A printed decimal approximation alone cannot choose the exceptional orbit.

## [Infinitely many near misses without a collision](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/NearMisses.md)

With a precisely chosen launch the pair never collides, yet its late minimum distances shrink like 1/t⁴. A small remaining torque explains why the pair keeps missing. A rounded setting gives no such guarantee.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAverageExample.lean#L65)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `unit` and replay its imports.

1. `lake build ThreeBody.SpatialAverageExample`
2. `lake env leanchecker --fresh ThreeBody.SpatialAverageExample`

</details>

## [Infinitely many near misses at fixed energy and angular momentum](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Integrals.md)

Prescribe the masses, energy and angular momentum. A carefully aimed pair still misses forever by distances tending to zero. There are genuinely spatial examples for nonzero spin and planar ones including zero spin.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAverageLevels.lean#L50) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditIntegrals.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `levels` and replay its imports.

1. `lake build ThreeBody.SpatialAverageLevels`
2. `lake env leanchecker --fresh ThreeBody.SpatialAverageLevels`

</details>

## [How the initial gap affects the closest passes](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/GapScale.md)

Shrink the pair’s starting distance. The coefficient governing the late misses can become arbitrarily small at the same energy and angular momentum. Both proved bounds scale with the seventh power of that distance.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAverageGaps.lean#L30)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `planar_gap` and replay its imports.

1. `lake build ThreeBody.SpatialAverageGaps`
2. `lake env leanchecker --fresh ThreeBody.SpatialAverageGaps`

</details>

## [How the angle of escape controls the closest passes](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Torque.md)

When the limiting ellipse flattens, compare its direction with the escape velocity. An oblique angle leaves a leading torque that rules out every sufficiently late collision. The first term alone cannot decide the exceptional angles.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAverageSharp.lean#L39) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditTorque.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `sharp` and replay its imports.

1. `lake build ThreeBody.SpatialAverageSharp`
2. `lake env leanchecker --fresh ThreeBody.SpatialAverageSharp`

</details>

## [How a collision turns into a near miss](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Axis.md)

With the third body on the symmetry axis, zero sideways speed gives repeated contacts. A small nonzero speed gives a positive gap of the order of the speed squared. Symmetry preserves the relevant spin.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAxisThreshold.lean#L50) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditAxis.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `window` and replay its imports.

1. `lake build ThreeBody.SpatialAxisThreshold`
2. `lake env leanchecker --fresh ThreeBody.SpatialAxisThreshold`

</details>

## [The sideways velocity for infinitely many near misses](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Tuning.md)

At each outward speed of at least one in this experiment, just one initial sideways setting leaves zero final pair spin. A comparison of two launches proves strict increase through that setting.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutLinkUnique.lean#L52) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditTuning.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `at_speed` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutLinkUnique`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutLinkUnique`

</details>

## [How a small change in launch velocity changes the closest approach](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Sensitivity.md)

For fixed outward speed in the family, a derivative of the final spin controls how a small aiming error changes the late gap. Halving the error cuts that gap by about four.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSmoothResults.lean#L47) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSensitivity.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `fixed_speed` and replay its imports.

1. `lake build ThreeBody.SpatialSmoothResults`
2. `lake env leanchecker --fresh ThreeBody.SpatialSmoothResults`

</details>

## [Which launches produce a collision?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Collisions.md)

Keep the outward speed fixed in this family. Choose even the millionth pass. Exactly one allowed sideways velocity produces a collision then and no other future contact. The sequence of such settings approaches the launch that misses forever.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTuneResults.lean#L46)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `classification` and replay its imports.

1. `lake build ThreeBody.SpatialTuneResults`
2. `lake env leanchecker --fresh ThreeBody.SpatialTuneResults`

</details>

## [Which pass comes closest?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Closest.md)

Neighboring passes can tie for closest approach. Comparing their gap curves distinguishes a tie from a single closest pass and from an infimum never attained.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutStepsResult.lean#L70) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditClosest.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `fixed_speed` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutStepsResult`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutStepsResult`

</details>

## [Which way did we miss the velocity?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Spacing.md)

Slightly below the selected velocity the gap follows a quadratic law. Slightly above it increasingly close collision settings can give much smaller gaps. The sign of the aiming error matters.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSpacingResults.lean#L61) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSpacing.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `fixed_speed` and replay its imports.

1. `lake build ThreeBody.SpatialSpacingResults`
2. `lake env leanchecker --fresh ThreeBody.SpatialSpacingResults`

</details>

## [When do the closest passes begin and end?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Windows.md)

Approach the selected velocity from above. Measure when the pair first and last comes within a quarter of its own limiting pass distance. The ratio of the waits tends to √3.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialProfileQuarter.lean#L28) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditWindows.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `quarter` and replay its imports.

1. `lake build ThreeBody.SpatialProfileQuarter`
2. `lake env leanchecker --fresh ThreeBody.SpatialProfileQuarter`

</details>
