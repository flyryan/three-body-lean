# What can you tell from the first lineup?

[All questions](../INDEX.md) · [Short explanation](../FALLS.md) · [How to check](../../CHECKING.md)

Pick the longest side of a scalene triangle. With equal masses, the opposite bead will be in the middle. With unequal masses a small change of position can defeat that prediction. Comparing the rates at which triangles shrink also lets us recover a release from its first lineup, given the masses, gravity, energy, labels and scale.

## [Which body ends up in the middle?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FirstMiddle.md)

Release a triangle with three different side lengths from rest. The body opposite the longest side always ends up in the middle exactly when the masses agree. Otherwise a small shift of the apex can defeat the rule.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstMiddle.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/LongestSide.lean#L61)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `keeps_longest_iff` and replay its imports.

1. `lake build ThreeBody.LongestSide`
2. `lake env leanchecker --fresh ThreeBody.LongestSide`

</details>

## [Can the sides of a falling triangle trade places?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SideOrdering.md)

Compare how fast two sides shrink after release from rest. For equal masses the longer side stays longer until the first lineup. For every other mass list some triangle reverses the order.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstMiddle.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/OrderingIff.lean#L79)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `keeps_order_iff` and replay its imports.

1. `lake build ThreeBody.OrderingIff`
2. `lake env leanchecker --fresh ThreeBody.OrderingIff`

</details>

## [Can you reconstruct a fall from one photograph?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/BrakeMap.md)

With masses, gravity and negative energy fixed, a labelled first lineup at a known scale determines at most one release from rest, up to placement. Comparing contraction rates pins down the elapsed time even if two bodies meet.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstSyzygy.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/ReleaseCongruence.lean#L70)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `Contact.rigid_inverse` and replay its imports.

1. `lake build ThreeBody.ReleaseCongruence`
2. `lake env leanchecker --fresh ThreeBody.ReleaseCongruence`

</details>

## [Can we aim for any first lineup?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Existence.md)

Mark three labelled places on a ruler, allowing two to coincide. At zero energy three equal masses can emerge together and first line up there. The proof prevents an earlier collision when taking a limit of triangles. It gives no launch velocity.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstAlignment.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/Conjecture50.lean#L79)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `conjecture50` and replay its imports.

1. `lake build ThreeBody.Conjecture50`
2. `lake env leanchecker --fresh ThreeBody.Conjecture50`

</details>

## [How far apart can the bodies be at their first lineup?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/OneCutoff.md)

Fix a negative energy and place the middle body halfway between the other two. There is one upper limit on the span. Every shorter positive span gives one release, up to placement. The limit itself fails. The rule works for any interior fraction.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstSyzygy.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/OneCutoff.lean#L74)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `Cutoff.unique_launch` and replay its imports.

1. `lake build ThreeBody.OneCutoff`
2. `lake env leanchecker --fresh ThreeBody.OneCutoff`

</details>

## [Which lineups lie just beyond reach?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LineupBoundary.md)

Flatten the starting triangle until it is about to become a line. The missing but approachable records lie on three curves, one per middle label.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/ClosedLineups.lean#L53) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#starting-almost-on-a-line)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `outline_eq` and replay its imports.

1. `lake build ThreeBody.ClosedLineups`
2. `lake env leanchecker --fresh ThreeBody.ClosedLineups`

</details>

## [Which first lineups are impossible?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/MissingLineups.md)

With unit masses and gravity at energy −5/2, consecutive gaps of 0.9999 pass an energy check. Yet they are too wide for a first lineup from rest. The proof excludes even a sequence of releases approaching this picture.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/UniformExclusion.lean#L24)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `uniform_closure` and replay its imports.

1. `lake build ThreeBody.UniformExclusion`
2. `lake env leanchecker --fresh ThreeBody.UniformExclusion`

</details>

## [Which triangle makes two chosen bodies collide first?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/BinaryLineups.md)

If the first lineup is a two-body collision, the cutoff disappears. At fixed negative energy, every positive distance to the third body gives one starting triangle.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstSyzygy.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/AllBinary.lean#L62)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `all_binary` and replay its imports.

1. `lake build ThreeBody.AllBinary`
2. `lake env leanchecker --fresh ThreeBody.AllBinary`

</details>

## [How close do two bodies get at the first lineup?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ClosePair.md)

At the end of the boundary curve, halving the initial close pair's share of the span cuts its final share by a factor tending to 128. The first nonzero term is a seventh power.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/PairSeries.lean#L46)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `ninth` and replay its imports.

1. `lake build ThreeBody.PairSeries`
2. `lake env leanchecker --fresh ThreeBody.PairSeries`

</details>

## [Two nearly identical triangles and a factor of 49](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Angles.md)

Aim the distant body above a pair’s center of mass, then above its midpoint. With unequal partners the ratio of their final gaps tends to 49 as the starting distance grows. The two offsets from the direction that gives contact are in a seven-to-one ratio in the limit, and the gap depends quadratically on the offset.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/TiltComparison.lean#L76) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#changing-the-starting-angle) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditAngles.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `forty_nine` and replay its imports.

1. `lake build ThreeBody.TiltComparison`
2. `lake env leanchecker --fresh ThreeBody.TiltComparison`

</details>

## [How long can three bodies go without lining up?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LineupTime.md)

At negative energy and zero total angular momentum, a bound on the duration of a triangle gives a deadline for a lineup, including a possible collision. It does not choose the middle body.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/FreeTimer.lean#L62)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `span_lt` and replay its imports.

1. `lake build ThreeBody.FreeTimer`
2. `lake env leanchecker --fresh ThreeBody.FreeTimer`

</details>

## [Can one snapshot tell you how the bodies got there?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Snapshots.md)

A photograph of a triangle partway through a fall leaves a choice of histories. Given the masses, gravity, labels and scale, add the total energy or the time since release from rest. Comparing the falls then fixes even the velocities.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/InteriorUnique.lean#L67)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `snapshot` and replay its imports.

1. `lake build ThreeBody.InteriorUnique`
2. `lake env leanchecker --fresh ThreeBody.InteriorUnique`

</details>

## [When can a photograph be taken?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ArrivalTimes.md)

A photograph of a triangle could have been taken at any positive time after release from rest. Three distinct bodies on a line require more than a minimum wait. In both cases, increasing the allowed time increases the energy.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/LineSchedule.lean#L85)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `all_schedules` and replay its imports.

1. `lake build ThreeBody.LineSchedule`
2. `lake env leanchecker --fresh ThreeBody.LineSchedule`

</details>
