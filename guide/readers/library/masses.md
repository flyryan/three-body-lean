<a name="which-masses-require-the-most-detail"></a>

# Dependence of reconstruction order on the masses

[Index](../INDEX.md) · [Results](../SIZE.md) · [Verification](../../CHECKING.md)

Here the masses and gravity are supplied and the energy is unknown. The order concerns the data needed at a binary collision, conditional on its occurrence. Exact classification and classification from an approximate mass ratio are different problems.

<a name="which-order-do-these-three-masses-need"></a>

## [The order for a given mass list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/MassTest.md)

Polynomial sign tests select the least sufficient order among 16, 18, 19 and 20. They make no prediction of a collision.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Inertia.pdf) · [`all_cutoffs`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactKnownFour.lean#L61) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#the-mass-calculator) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditMassTest.md) · [`ThreeBody.SpaceFlyoutCoulombImpactKnownFour`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-the-three-masses-set-the-length-of-a-collision-record"></a>

## [Variation of the lighter split](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Thresholds.md)

With heaviest mass 15,000 the split 495 and 505 requires order 18, while 496 and 504 requires order 16. Such transitions can occur between adjacent points of arbitrarily fine grids.

[`transfer`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTransferInteger.lean#L42) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditThresholds.md) · [`ThreeBody.SpatialTransferInteger`](../../CHECKING.md#checking-one-main-theorem)

<a name="only-three-choices-of-the-heaviest-mass-can-require-the-longest-records"></a>

## [Three exceptional ratios at most](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ThreeRatios.md)

With both lighter masses fixed, at most three real choices of the heaviest mass require order above 18. Proximity to an exceptional value does not establish equality.

[`at_most_three`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceRarityThree.lean#L62) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditThreeRatios.md) · [`ThreeBody.SpaceRarityThree`](../../CHECKING.md#checking-one-main-theorem)

<a name="which-masses-make-a-collision-hardest-to-read"></a>

## [Counting exceptional ratios](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LightSplit.md)

Two thresholds in the lighter mass share govern the count. There are three exceptional choices for lighter masses 41 and 59 and none for 42 and 58. The result specifies both endpoints.

[`splits`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceRaritySplits.lean#L22) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-two-changes-in-the-count) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditLightSplit.md) · [`ThreeBody.SpaceRaritySplits`](../../CHECKING.md#checking-one-main-theorem)

<a name="when-does-a-collision-first-need-a-longer-record"></a>

## [The first failure of order 16](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/CriticalMass.md)

At the smallest ratio of the heaviest mass to the sum of the other two where order 16 fails, a single unordered split requires order 18. The ratio is approximately 11.70129.

[`optimum`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceRarityOptimal.lean#L38) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-critical-mass-ratio) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditCriticalMass.md) · [`ThreeBody.SpaceRarityOptimal`](../../CHECKING.md#checking-one-main-theorem)

<a name="why-the-first-mass-threshold-has-no-formula-in-radicals"></a>

## [Algebraicity of the optimal ratio and split](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/CriticalAlgebra.md)

The ratio and the corresponding smaller share have algebraic degrees 401 and 802. Neither is expressible in radicals over the rationals.

[`physical_threshold`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialCriticalThreshold.lean#L58) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditCriticalAlgebra.md) · [`ThreeBody.SpatialCriticalThreshold`](../../CHECKING.md#checking-one-main-theorem)

<a name="why-two-polynomial-signs-are-necessary"></a>

## [Optimality of two polynomial signs](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/TwoSigns.md)

For masses 100q, 41 and 59 with rational q ≥ 0.59, the signs of two polynomials in q of degrees 1 and 29 suffice. Among tests using only signs of rational-coefficient polynomials in q, neither a single sign nor any finite family of degrees below 29 suffices.

[`optimal`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceRarityPhysicalTests.lean#L86) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditTwoSigns.md) · [`ThreeBody.SpaceRarityPhysicalTests`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-to-classify-500000-splits-in-at-most-34-tests"></a>

## [A search on a finite grid](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/GridSearch.md)

In the near-threshold regime the exceptional splits form a single interval. Searching on its two sides classifies 500,000 unordered integer splits with at most 34 tests.

[`exact_set`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSplitSearchExact.lean#L35) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditGridSearch.md) · [`ThreeBody.SpatialSplitSearchExact`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-six-splits-become-seventy-eight"></a>

## [Six and seventy-eight exceptional splits](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/MillionSplits.md)

With a million units to split between the lighter bodies and 11,701,288 in the heaviest, exactly six unordered integer splits need order 18. Increasing the heaviest mass by 12 raises the count to 78.

[`million`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialMassProbeMillion.lean#L54) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditMillionSplits.md) · [`ThreeBody.SpatialMassProbeMillion`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-accurately-must-we-measure-the-mass-ratio"></a>

## [Absolute precision for a bounded denominator](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/MassPrecision.md)

For masses 100q, 41 and 59 with rational q ≥ 0.59 and reduced denominator at most a million, an absolute error of 2⁻³⁸ in q suffices. Twice this error permits two different orders.

[`Ready.sharp`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialFareyRadius.lean#L72) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-measurement-limit) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditMassPrecision.md) · [`ThreeBody.SpatialFareyRadius`](../../CHECKING.md#checking-one-main-theorem)

<a name="when-one-more-binary-place-loses-information"></a>

## [Failure of monotonicity under nearest rounding](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Rounding.md)

In the same family with reduced denominator at most 11, rounding q to the nearest quarter suffices while rounding to the nearest eighth can fail. Midpoint ties round up. The decision boundaries of the two grids differ.

[`valid`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialRoundingProfile.lean#L55) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-direct-rounding) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditRounding.md) · [`ThreeBody.SpatialRoundingProfile`](../../CHECKING.md#checking-one-main-theorem)
