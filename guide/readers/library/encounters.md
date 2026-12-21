# Did a short calculation miss a close pass?

[All questions](../INDEX.md) · [Short explanation](../PASSES.md) · [How to check](../../CHECKING.md)

Watch the distance dip below 0.6, climb, then dip again. This can be one visit or two. Proving the distance got back above the cutoff in between separates them. For the benchmark, Lean verifies the implication from acceptance. The large trajectory files also require a program run.

## [Seven close passes](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Seven.md)

Multiply all the small starting velocities in this example by one number from −2 to 2. Even zero is allowed. Running the interval checker on one 480-step file covers seven close passes through time 12 for that whole range.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialRibbonUniform.lean#L41)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `uniform` and replay its imports.

1. `lake build ThreeBody.SpatialRibbonUniform`
2. `lake env leanchecker --fresh ThreeBody.SpatialRibbonUniform`

</details>

## [How do we know there were exactly seven close passes?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Encounters.md)

Seven dips below 0.6 could form fewer visits. The checker also proves all three distances clear the threshold between them. Its conclusion requires an accepted file.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceNewtonEventResult.lean#L64) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#counting-all-seven-encounters) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditEncounters.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `seven_from_start` and replay its imports.

1. `lake build ThreeBody.SpaceNewtonEventResult`
2. `lake env leanchecker --fresh ThreeBody.SpaceNewtonEventResult`

</details>

## [Following three bodies all the way to time 12](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Twelve.md)

Near the fifth approach the closest two bodies come about 0.00853 units apart. Shorter integration steps help keep the error under control. The data file is tested separately.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialNominalResult.lean#L49) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#following-the-orbit-to-time-12) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditTwelve.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `from_start` and replay its imports.

1. `lake build ThreeBody.SpatialNominalResult`
2. `lake env leanchecker --fresh ThreeBody.SpatialNominalResult`

</details>

## [Seven close passes at every launch speed in the experiment](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Ribbon.md)

A single changing speed multiplier preserves even the identity of the closest pass. One family calculation covers the continuum from −2 to 2. Lean proves what follows from the interval checks.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialRibbonResult.lean#L41) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-full-speed-range) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditRibbon.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `all_speeds` and replay its imports.

1. `lake build ThreeBody.SpatialRibbonResult`
2. `lake env leanchecker --fresh ThreeBody.SpatialRibbonResult`

</details>

## [Two numerical examples checked entirely by Lean’s kernel](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/KernelRuns.md)

For a short forecast and a two-pass example the kernel evaluates the proposed data directly. One can check the physical conclusion without trusting a separate numerical run.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialFlybyTurns.lean#L48) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditKernelRuns.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `from_input` and replay its imports.

1. `lake build ThreeBody.SpatialFlybyTurns`
2. `lake env leanchecker --fresh ThreeBody.SpatialFlybyTurns`

</details>

## [What happens after the seventh close encounter?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LongRun.md)

Extending the observation to time 49 gives 27 visits. The first twenty alternate but the pattern breaks. Longer verified lists can also settle shorter time windows. Acceptance uses a program run.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialLongConfirm.lean#L51) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-longer-trajectories) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditLongRun.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `run49` and replay its imports.

1. `lake build ThreeBody.SpatialLongConfirm`
2. `lake env leanchecker --fresh ThreeBody.SpatialLongConfirm`

</details>

## [How long are the bodies close together?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Crossings.md)

Add up the intervals during which some distance is below 0.6. The time-49 calculation gives about 5.236 time units. Its bounds come from checks on the entry and exit times.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTimingResult.lean#L49) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-entry-and-exit-times) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditCrossings.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `schedule49` and replay its imports.

1. `lake build ThreeBody.SpatialTimingResult`
2. `lake env leanchecker --fresh ThreeBody.SpatialTimingResult`

</details>

## [Which predictions survive changes to the starting data?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Families.md)

Move all 22 starting inputs a little, including gravity and masses. One accepted calculation controls every combination in the box. The allowed box through time 49 is much smaller.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialFamilySeven.lean#L57) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#changing-all-the-inputs) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditFamilies.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `through12` and replay its imports.

1. `lake build ThreeBody.SpatialFamilySeven`
2. `lake env leanchecker --fresh ThreeBody.SpatialFamilySeven`

</details>

## [How much can the starting data change?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Transport.md)

A different error calculation permits changes up to 2⁻⁴¹ per input for the seven-pass test. The fifth approach stays closest. The numerical check covers this box only.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTransportRankWide.lean#L30) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#tracking-signed-errors) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditTransport.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `rankWide` and replay its imports.

1. `lake build ThreeBody.SpatialTransportRankWide`
2. `lake env leanchecker --fresh ThreeBody.SpatialTransportRankWide`

</details>

## [What if the starting measurements are uncertain?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Uncertainty.md)

Bounds on positions can trap the times of visits between two sets. Counting distinct visits needs extra separation. A box of allowed inputs alone gives no probability.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/ProbeEvents.lean#L56) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#the-observation-clock)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `Reliable.sandwich` and replay its imports.

1. `lake build ThreeBody.ProbeEvents`
2. `lake env leanchecker --fresh ThreeBody.ProbeEvents`

</details>

## [How much work would seven close passes take?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/EncounterBudget.md)

The proposed budget has 864 steps. Lean verifies the arithmetic and search given bounds on the motion. Those physical bounds across the 22 inputs still need proof.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SevenOutput.lean#L64)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `Scan.forty_bits` and replay its imports.

1. `lake build ThreeBody.SevenOutput`
2. `lake env leanchecker --fresh ThreeBody.SevenOutput`

</details>
