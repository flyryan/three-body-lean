# What difference can a trillionth in velocity make?

[All questions](../INDEX.md) · [Short explanation](../PASSES.md) · [How to check](../../CHECKING.md)

In a particular unit-mass experiment an interval only a trillionth wide contains 22 collision settings. Counting how neighborhoods of the collision settings overlap explains the probability law for small targets. The distribution of the initial velocities matters. No law here describes all random three-body systems.

## [Which pass will bring the pair closest?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Precision.md)

In a specified interval one trillionth wide, the kernel counts 22 collision velocities for each allowed outward speed. At the exact midpoint the 19,640th pass is closest and both bodies survive.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/WaveSevenResults.lean#L25) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/moments/README.md) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditPrecision.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `counts` and replay its imports.

1. `lake build ThreeBody.WaveSevenResults`
2. `lake env leanchecker --fresh ThreeBody.WaveSevenResults`

</details>

## [A prediction nearly 20,000 passes ahead](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Boxes.md)

Over two tiny rectangles of launch velocities the order-five calculation bounds the dates of the closest passes. An upper bound on distance alone still allows zero.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/WaveFiveDates.lean#L40) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/wavekernel/README.md) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditBoxes.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `deep` and replay its imports.

1. `lake build ThreeBody.WaveFiveDates`
2. `lake env leanchecker --fresh ThreeBody.WaveFiveDates`

</details>

## [Can a small velocity error change the chance of a collision?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Risk.md)

A uniform draw from the small velocity interval hits an exact collision with probability zero. A device that maps neighboring readings to one setting can change that probability. How it rounds matters.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialNoiseResults.lean#L15)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `all_speeds` and replay its imports.

1. `lake build ThreeBody.SpatialNoiseResults`
2. `lake env leanchecker --fresh ThreeBody.SpatialNoiseResults`

</details>

## [How likely is a very close pass?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Chance.md)

Draw the sideways velocity uniformly from the specified range. For tiny targets, making the radius eight times smaller roughly halves the chance of ever entering. The cube root comes from overlapping intervals around collision settings.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTubeResults.lean#L47) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditChance.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `fixed_speed` and replay its imports.

1. `lake build ThreeBody.SpatialTubeResults`
2. `lake env leanchecker --fresh ThreeBody.SpatialTubeResults`

</details>

## [How long until the first close pass?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Waiting.md)

Among launches that ever reach the target, seeing a fixed fraction takes about twice as long when the target shrinks by 64. The limiting period converts the pass count to physical time.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialWaitResults.lean#L31) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditWaiting.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `fixed_speed` and replay its imports.

1. `lake build ThreeBody.SpatialWaitResults`
2. `lake env leanchecker --fresh ThreeBody.SpatialWaitResults`

</details>

## [What changes if some launch velocities are more likely?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Sampling.md)

A smooth bias in the choice of velocity can change the chance of a close approach while preserving the waiting-time curve among successful launches. Concentrating near one collision setting can instead favor first-pass encounters.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialWeightResults.lean#L44) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSampling.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `general` and replay its imports.

1. `lake build ThreeBody.SpatialWeightResults`
2. `lake env leanchecker --fresh ThreeBody.SpatialWeightResults`

</details>

## [From launch velocity to final rotation and back](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Spin.md)

The escaping body pulls unequally on two initially stationary partners. In the example this leaves a positive final spin. Lean proves the error rule. Running the program supplies the displayed decimals.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutShiftBatch.lean#L47) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/wave/README.md) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSpin.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `spin` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutShiftBatch`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutShiftBatch`

</details>

## [Calculating the sideways velocity without following the orbit](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Wave.md)

Successive corrections remove the part of the torque that cancels around a cycle. A bound on the remaining future contribution certifies the answer if the calculation succeeds.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutWaveRun.lean#L43) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/shooting/README.md) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditWave.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `run_ok` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutWaveRun`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutWaveRun`

</details>

## [Choosing how close the bodies pass](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Aiming.md)

Request a sufficiently small positive gap in the specified launch range. Two velocity settings give it. A gap prescribed for a single pass and a gap approached in the limit are different requests.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutPeriInverse.lean#L66) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/shooting/README.md#safe-intervals) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditAiming.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `two` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutPeriInverse`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutPeriInverse`

</details>
