# Can a missing measurement be recovered?

[All questions](../INDEX.md) · [Short explanation](../LIMITS.md) · [How to check](../../CHECKING.md)

Vary just the starting speed multiplier, then compare two predictions. Bounding the change of their errors gives stronger information than examining the size of either error alone. If twelve inputs vary, the separate 91-selection result concerns a quadratic approximation. Its physical interpretation still needs derivative bounds.

## [What can we recover from measurements?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Measurements.md)

A falling triangle's changing spread carries information about its velocities. Ask which starting data are known before interpreting a slope as evidence of direct collapse.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/TraceLaunch.lean#L51)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `by_slope` and replay its imports.

1. `lake build ThreeBody.TraceLaunch`
2. `lake env leanchecker --fresh ThreeBody.TraceLaunch`

</details>

## [How accurate are the predictions if the starting speeds change?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Predictions.md)

Seven times and seven distances give fourteen predictions. Compare each with a proposed polynomial and enclose the error. The implication depends on a successful numerical check.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTransportPredictions.lean#L31) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#tracking-signed-errors) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditPredictions.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `table_test` and replay its imports.

1. `lake build ThreeBody.SpatialTransportPredictions`
2. `lake env leanchecker --fresh ThreeBody.SpatialTransportPredictions`

</details>

## [Finding the launch speed from close passes](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Recovery.md)

Two labelled measurements can constrain one common speed multiplier despite rounding. Eliminating a term shared by the two quadratic predictions bounds the uncertainty. Changing the calibration changes the problem.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceNewtonDecodePair.lean#L70) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-full-speed-range) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditRecovery.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `all_pairs` and replay its imports.

1. `lake build ThreeBody.SpaceNewtonDecodePair`
2. `lake env leanchecker --fresh ThreeBody.SpaceNewtonDecodePair`

</details>

## [Distinguishing two nearly identical launches](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Refine.md)

Two test launches differ by only 2⁻⁹⁰ in their multipliers. The program refines candidate intervals even with six readings replaced. Its guarantee still requires the supplied data and error assumptions.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceNewtonSecRefineStep.lean#L78) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#improving-the-launch-estimate) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditRefine.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `next_ok` and replay its imports.

1. `lake build ThreeBody.SpaceNewtonSecRefineStep`
2. `lake env leanchecker --fresh ThreeBody.SpaceNewtonSecRefineStep`

</details>

## [Two exact readings identify the launch](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Secants.md)

At fixed calibration any two labelled measurements identify the multiplier. No single slot always does. This argument bounds the change in prediction error between launches and uses a separate numerical check.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialRibbonExact.lean#L58) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-changes-in-the-errors) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSecants.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `Measurements.identify` and replay its imports.

1. `lake build ThreeBody.SpatialRibbonExact`
2. `lake env leanchecker --fresh ThreeBody.SpatialRibbonExact`

</details>

## [What twelve readings can recover](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ReadingTable.md)

Erase any two of fourteen readings. Lean checks all 91 choices for the stored quadratic model in a specified box. The same conclusion about actual orbits needs derivative bounds.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/ReadingForward.lean#L47) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditReadingTable.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `inverse_from_source` and replay its imports.

1. `lake build ThreeBody.ReadingForward`
2. `lake env leanchecker --fresh ThreeBody.ReadingForward`

</details>
