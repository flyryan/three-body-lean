# Which masses require the most detail?

[All questions](../INDEX.md) · [Short explanation](../SIZE.md) · [How to check](../../CHECKING.md)

Keep the light masses at 41 and 59 and vary the heaviest. Just three real choices require more than order 18. Testing polynomial signs separates the cases. Deciding from rounded masses needs a separate error analysis. A rational input and an unknown real number with a printed decimal expansion are different data.

## [Which order do these three masses need?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/MassTest.md)

A polynomial sign test selects 16, 18, 19 or 20 for known masses. It concerns the record required if a collision occurs. It cannot predict a collision from the masses.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Inertia.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactKnownFour.lean#L61) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#the-mass-calculator) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditMassTest.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `all_cutoffs` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutCoulombImpactKnownFour`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutCoulombImpactKnownFour`

</details>

## [How the three masses set the length of a collision record](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Thresholds.md)

With a heaviest mass of 15,000, changing 495 and 505 to 496 and 504 lowers the order from 18 to 16. Adjacent splits can straddle the threshold even in very fine grids.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTransferInteger.lean#L42) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditThresholds.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `transfer` and replay its imports.

1. `lake build ThreeBody.SpatialTransferInteger`
2. `lake env leanchecker --fresh ThreeBody.SpatialTransferInteger`

</details>

## [Only three choices of the heaviest mass can require the longest records](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ThreeRatios.md)

Fix the two lighter masses and vary the heaviest over real values. At most three choices require an order beyond 18. Finding a decimal near one does not prove exact equality.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceRarityThree.lean#L62) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditThreeRatios.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `at_most_three` and replay its imports.

1. `lake build ThreeBody.SpaceRarityThree`
2. `lake env leanchecker --fresh ThreeBody.SpaceRarityThree`

</details>

## [Which masses make a collision hardest to read?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LightSplit.md)

Two thresholds in the lighter mass share control how many exceptional heaviest masses exist. There are three for 41 and 59 and none for 42 and 58. Endpoint conventions matter.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceRaritySplits.lean#L22) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-two-changes-in-the-count) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditLightSplit.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `splits` and replay its imports.

1. `lake build ThreeBody.SpaceRaritySplits`
2. `lake env leanchecker --fresh ThreeBody.SpaceRaritySplits`

</details>

## [When does a collision first need a longer record?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/CriticalMass.md)

Begin increasing the heaviest mass relative to the other two. At the first ratio where 16 fails, a single split of the remaining mass needs 18. The ratio is about 11.70129.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceRarityOptimal.lean#L38) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-critical-mass-ratio) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditCriticalMass.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `optimum` and replay its imports.

1. `lake build ThreeBody.SpaceRarityOptimal`
2. `lake env leanchecker --fresh ThreeBody.SpaceRarityOptimal`

</details>

## [Why the first mass threshold has no formula in radicals](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/CriticalAlgebra.md)

Polynomial equations of degrees 401 and 802 pin down the first troublesome ratio and split. The symmetry of their algebraic roots rules out expressions using only rational arithmetic and radicals.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialCriticalThreshold.lean#L58) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditCriticalAlgebra.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `physical_threshold` and replay its imports.

1. `lake build ThreeBody.SpatialCriticalThreshold`
2. `lake env leanchecker --fresh ThreeBody.SpatialCriticalThreshold`

</details>

## [Why two polynomial signs are necessary](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/TwoSigns.md)

For masses 100q, 41 and 59 with rational q at least 0.59, two polynomial signs of degrees 1 and 29 suffice. One polynomial cannot do it. Neither can any finite list of degrees below 29.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceRarityPhysicalTests.lean#L86) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditTwoSigns.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `optimal` and replay its imports.

1. `lake build ThreeBody.SpaceRarityPhysicalTests`
2. `lake env leanchecker --fresh ThreeBody.SpaceRarityPhysicalTests`

</details>

## [How to classify 500,000 splits in at most 34 tests](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/GridSearch.md)

A search to either side of a central split locates the entire interval requiring extra detail. Within the near-threshold regime the proof certifies the returned set and bounds the calls.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSplitSearchExact.lean#L35) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditGridSearch.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `exact_set` and replay its imports.

1. `lake build ThreeBody.SpatialSplitSearchExact`
2. `lake env leanchecker --fresh ThreeBody.SpatialSplitSearchExact`

</details>

## [How six splits become seventy-eight](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/MillionSplits.md)

With 11,701,288 units in the heaviest mass and a million to divide between the others, just six unordered integer splits need order 18. Tests near both ends settle all half a million choices.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialMassProbeMillion.lean#L54) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditMillionSplits.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `million` and replay its imports.

1. `lake build ThreeBody.SpatialMassProbeMillion`
2. `lake env leanchecker --fresh ThreeBody.SpatialMassProbeMillion`

</details>

## [How accurately must we measure the mass ratio?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/MassPrecision.md)

For masses 100q, 41 and 59 with rational q at least 0.59 and denominator at most a million, an absolute error of 2⁻³⁸ in q suffices. Double that error and two orders can look the same. Neighboring fractions explain the threshold.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialFareyRadius.lean#L72) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-measurement-limit) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditMassPrecision.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `Ready.sharp` and replay its imports.

1. `lake build ThreeBody.SpatialFareyRadius`
2. `lake env leanchecker --fresh ThreeBody.SpatialFareyRadius`

</details>

## [When one more binary place loses information](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Rounding.md)

For 100q, 41 and 59 with rational q at least 0.59 and denominator at most 11, rounding q to the nearest quarter succeeds. Rounding to the nearest eighth can fail. The two grids put their decision boundaries in different places. Halfway cases round up.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialRoundingProfile.lean#L55) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-direct-rounding) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditRounding.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `valid` and replay its imports.

1. `lake build ThreeBody.SpatialRoundingProfile`
2. `lake env leanchecker --fresh ThreeBody.SpatialRoundingProfile`

</details>
