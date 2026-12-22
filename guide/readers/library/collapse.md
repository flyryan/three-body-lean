<a name="how-do-you-aim-at-a-simultaneous-collision"></a>

# Direct total collision

[Index](../INDEX.md) · [Results](../LIMITS.md) · [Verification](../../CHECKING.md)

Fix positive masses, gravity, a noncollinear configuration and a centre-of-mass velocity. A collapse is direct if no earlier syzygy occurs. A specified duration determines a unique direct launch. Specifying the energy leads to a different count.

<a name="which-velocities-take-a-triangle-to-total-collision"></a>

## [The boundary-value problem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/DirectCollapse.md)

For each positive duration there is exactly one initial velocity triple leading to direct collapse. At prescribed nonnegative energy there is also a unique direct launch.

[`physical_time`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/PhysicalLaunch.lean#L22) · [`ThreeBody.PhysicalLaunch`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-fast-must-the-triangle-change-shape"></a>

## [Approach to equilateral shape](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ShapeRate.md)

A necessary rate of convergence to the equilateral shape excludes some launches even when all three distances are initially decreasing.

[`exclusion_by_shape`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SlowTriangle.lean#L94) · [`ThreeBody.SlowTriangle`](../../CHECKING.md#checking-one-main-theorem)

<a name="which-way-must-the-triangle-turn"></a>

## [Initial turning of the intermediate side](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Turning.md)

Orient the intermediate side of a scalene triangle from the endpoint farther from the third body. Direct collapse requires this directed edge to start turning away from the third body. The condition is only necessary.

[`Collapse.middle_side`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/MiddleDirection.lean#L54) · [`ThreeBody.MiddleDirection`](../../CHECKING.md#checking-one-main-theorem)

<a name="test-a-launch-with-exact-numbers"></a>

## [Exact rejection of one launch](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ExactLaunch.md)

For one rational example the proposed velocities are excluded while two other choices have the same energy and lead to direct collapse. The test can also be inconclusive.

[`two_others`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/ExactExamples.lean#L29) · [`ThreeBody.ExactExamples`](../../CHECKING.md#checking-one-main-theorem)

<a name="will-these-starting-velocities-lead-to-triple-collision"></a>

## [Equilateral initial data](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/StartingData.md)

At nonnegative energy a direct collapse from an equilateral triangle requires and suffices that all relative velocities be given by the same inward dilation.

[`equilateral_test`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/Equilateral.lean#L84) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#testing-the-whole-future) · [`ThreeBody.Equilateral`](../../CHECKING.md#checking-one-main-theorem)

<a name="why-there-are-exactly-two-direct-launches"></a>

## [Exactly two launches at small scale](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/TwoLaunches.md)

At fixed negative energy a sufficiently small triangle has exactly two direct launches, distinguished by their arrival times. The result does not give that count at arbitrary scale.

[`exactly_two_negative`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/TwoNegative.lean#L62) · [`ThreeBody.TwoNegative`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-many-ways-can-a-triangle-collapse"></a>

## [A pair with opposite initial dilation rates](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/NegativeEnergy.md)

For masses 17, 26 and 41 in the specified triangle one direct launch first expands and the other first contracts. Lean proves the count of two. The refined arrival times come from separate computations.

[`diagram`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/UnequalLaunch.lean#L62) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#negative-energy) · [`ThreeBody.UnequalLaunch`](../../CHECKING.md#checking-one-main-theorem)

<a name="when-three-ways-to-collapse-become-one"></a>

## [A conditional change in multiplicity](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/CollisionCounts.md)

For a nearly collinear initial triangle the proposed transition in the number of launches as energy varies depends on input bounds. The Lean argument is conditional and the decimal threshold comes from a separate calculation.

[`example_count`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/LowTriangle.lean#L78) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#the-collapse-threshold) · [`ThreeBody.LowTriangle`](../../CHECKING.md#checking-one-main-theorem)
