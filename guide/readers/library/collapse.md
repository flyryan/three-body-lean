# How do you aim at a simultaneous collision?

[All questions](../INDEX.md) · [Short explanation](../LIMITS.md) · [How to check](../../CHECKING.md)

Fix a genuine triangle, positive masses and gravity, and the velocity of its center. To meet in one unit of time without ever lining up earlier, there is exactly one choice of velocities. Prescribing nonnegative energy also determines a unique direct launch. For negative energy there can be two. The proofs compare the changes of size and shape. Estimates involving an earlier lineup answer a wider question.

## [Which velocities take a triangle to total collision?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/DirectCollapse.md)

Choose a genuine triangle and a center velocity. Each positive time to a triple meeting with no earlier lineup fixes a unique set of starting velocities. Specifying the energy instead changes the count.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/PhysicalLaunch.lean#L22)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `physical_time` and replay its imports.

1. `lake build ThreeBody.PhysicalLaunch`
2. `lake env leanchecker --fresh ThreeBody.PhysicalLaunch`

</details>

## [How fast must the triangle change shape?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ShapeRate.md)

Keep zooming in as the bodies approach. For a direct collapse the shape must approach equilateral fast enough. One explicit triangle fails this test despite all sides shrinking.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SlowTriangle.lean#L94)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `exclusion_by_shape` and replay its imports.

1. `lake build ThreeBody.SlowTriangle`
2. `lake env leanchecker --fresh ThreeBody.SlowTriangle`

</details>

## [Which way must the triangle turn?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Turning.md)

Pick the middle-length side of a triangle with three different side lengths. Look along it from the end farther from the third body. A direct collapse requires the sight line to start turning away from that third body. This test alone cannot certify a collapse.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/MiddleDirection.lean#L54)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `Collapse.middle_side` and replay its imports.

1. `lake build ThreeBody.MiddleDirection`
2. `lake env leanchecker --fresh ThreeBody.MiddleDirection`

</details>

## [Test a launch with exact numbers](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ExactLaunch.md)

One exact example rejects a proposed set of velocities yet admits two other choices at the same energy. The calculator can also return an inconclusive answer.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/ExactExamples.lean#L29)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `two_others` and replay its imports.

1. `lake build ThreeBody.ExactExamples`
2. `lake env leanchecker --fresh ThreeBody.ExactExamples`

</details>

## [Will these starting velocities lead to triple collision?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/StartingData.md)

At nonnegative energy an equilateral start admits a direct test. All relative velocities have to describe the same inward rescaling. This shortcut depends on the initial shape.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/Equilateral.lean#L84) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#testing-the-whole-future)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `equilateral_test` and replay its imports.

1. `lake build ThreeBody.Equilateral`
2. `lake env leanchecker --fresh ThreeBody.Equilateral`

</details>

## [Why there are exactly two direct launches](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/TwoLaunches.md)

At a fixed negative energy a sufficiently small triangle admits exactly two direct launches. Comparing their travel times separates a fast arrival from a slow one. For larger triangles the guide gives different bounds.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/TwoNegative.lean#L62)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `exactly_two_negative` and replay its imports.

1. `lake build ThreeBody.TwoNegative`
2. `lake env leanchecker --fresh ThreeBody.TwoNegative`

</details>

## [How many ways can a triangle collapse?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/NegativeEnergy.md)

With masses 17, 26 and 41 in a specified triangle, one direct launch grows first and one shrinks first. Lean proves there are two. The more precise arrival times come from separate computations.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/UnequalLaunch.lean#L62) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#negative-energy)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `diagram` and replay its imports.

1. `lake build ThreeBody.UnequalLaunch`
2. `lake env leanchecker --fresh ThreeBody.UnequalLaunch`

</details>

## [When three ways to collapse become one](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/CollisionCounts.md)

For an almost flat triangle a draft predicts a change in the number of ways to reach total collision as energy varies. The Lean counting argument assumes bounds. The proposed decimal threshold remains a separate calculation.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/LowTriangle.lean#L78) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#the-collapse-threshold)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `example_count` and replay its imports.

1. `lake build ThreeBody.LowTriangle`
2. `lake env leanchecker --fresh ThreeBody.LowTriangle`

</details>
